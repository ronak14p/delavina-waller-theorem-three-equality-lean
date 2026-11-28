-- Copyright 2026 Ronak Patel (Avon Labs)
-- SPDX-License-Identifier: Apache-2.0
module
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Star

@[expose] public section
noncomputable section
namespace LeafEquality
open SimpleGraph Finset
open scoped Classical
variable {V : Type*} [Fintype V] {T G : SimpleGraph V}

def leaves (T : SimpleGraph V) : Finset V := univ.filter fun v => T.degree v=1
def maximumLeaves (G : SimpleGraph V) :=
  (univ.filter (fun T : SimpleGraph V => T≤G ∧ T.IsTree)).sup (fun T => (leaves T).card)

theorem leaves_le (sub : T≤G) (tree : T.IsTree) : (leaves T).card≤maximumLeaves G :=
  le_sup (f:=fun T => (leaves T).card) (mem_filter.mpr ⟨mem_univ T, sub, tree⟩)

/-- Count the degrees on an independent set, using the crossing edges exactly once. -/
theorem cross_count (A : Finset V) (ind : T.IsIndepSet A) :
    ∑ a ∈ A, T.degree a = (T.between (A : Set V) (Aᶜ : Finset V)).edgeFinset.card := by
  let H := T.between (A : Set V) (Aᶜ : Finset V)
  have cross : H.IsBipartiteWith (A : Set V) (Aᶜ : Finset V) :=
    between_isBipartiteWith (by rw [coe_compl]; exact disjoint_compl_right)
  have same {a} (ha : a∈A) : T.neighborFinset a=H.neighborFinset a := by
    ext z
    simp only [mem_neighborFinset,H,between_adj]
    exact ⟨fun e => ⟨e,.inl ⟨ha,mem_compl.mpr (fun hz => ind ha hz e.ne e)⟩⟩,fun e => e.1⟩
  calc
    _ = ∑ a ∈ A, H.degree a := sum_congr rfl (fun a ha => by
      rw [←card_neighborFinset_eq_degree,←card_neighborFinset_eq_degree,same ha])
    _ = _ := isBipartiteWith_sum_degrees_eq_card_edges cross

/-- Any excess over degree two on the independent side contributes to the leaf bound. -/
theorem tree_count [Nontrivial V] (tree : T.IsTree) (A : Finset V) (ind : T.IsIndepSet A) :
    2*A.card + (∑ a ∈ A, (T.degree a-2)) =
      (T.between (A : Set V) (Aᶜ : Finset V)).edgeFinset.card +
        (A.filter (fun a => T.degree a=1)).card := by
  have point (a : V) : 2+(T.degree a-2) = T.degree a+(if T.degree a=1 then 1 else 0) := by
    have positive := tree.connected.preconnected.degree_pos_of_nontrivial a
    split <;> omega
  have count := sum_congr (s₁:=A) rfl (fun a _ => point a)
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,sum_boole,Nat.cast_id] at count
  rw [cross_count A ind] at count
  omega

theorem independent_bound [Nontrivial V] (tree : T.IsTree) (A : Finset V) (ind : T.IsIndepSet A) :
    2*A.card+1 ≤ Fintype.card V+(leaves T).card := by
  have count := tree_count tree A ind
  have smaller := card_le_card (edgeFinset_mono (show T.between (A : Set V) (Aᶜ : Finset V)≤T from between_le))
  have incl : A.filter (fun a => T.degree a=1) ⊆ leaves T :=
    fun _ h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩
  have bound := card_le_card incl
  have edges := tree.card_edgeFinset
  omega

/-- At equality all edges cross, every vertex on the independent side has degree
at most two, and each leaf is on that side. -/
theorem equality_in_tree [Nontrivial V] (tree : T.IsTree) (A : Finset V) (ind : T.IsIndepSet A)
    (eq : Fintype.card V+(leaves T).card ≤ 2*A.card+1) :
    T.IsBipartiteWith (A : Set V) (Aᶜ : Finset V) ∧
    (∀ a∈A, T.degree a≤2) ∧ (∀ v, T.degree v=1 → v∈A) := by
  let H := T.between (A : Set V) (Aᶜ : Finset V)
  let F := A.filter (fun a => T.degree a=1)
  have hsub : H.edgeFinset⊆T.edgeFinset := edgeFinset_mono between_le
  have fsub : F⊆leaves T := fun _ h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩
  have hh := card_le_card hsub
  have ff := card_le_card fsub
  have count := tree_count tree A ind
  change 2*A.card+_ = H.edgeFinset.card+F.card at count
  have edges := tree.card_edgeFinset
  have graph : H=T := edgeFinset_inj.mp (eq_of_subset_of_card_le hsub (by omega))
  have full : F=leaves T := eq_of_subset_of_card_le fsub (by omega)
  refine ⟨graph ▸ (show H.IsBipartiteWith (A : Set V) (Aᶜ : Finset V) from between_isBipartiteWith (by rw [coe_compl]; exact disjoint_compl_right)),?_,?_⟩
  · intro a ha
    have term := single_le_sum (fun i (_ : i ∈ A) => Nat.zero_le (T.degree i-2)) ha
    omega
  · intro v hv
    have vin : v∈leaves T := mem_filter.mpr ⟨mem_univ _,hv⟩
    rw [←full] at vin
    exact (mem_filter.mp vin).1

end LeafEquality
end

noncomputable section
namespace LeafEquality
open SimpleGraph Finset
open scoped Classical
variable {V : Type*} [Fintype V]

/-- A connected dominating set can be extended to a spanning tree in which every
vertex outside the set is a leaf. -/
theorem dominating_leaves [Nontrivial V] (G : SimpleGraph V) (K : Finset V)
    (hc : (G.induce (K : Set V)).Connected)
    (dom : ∀ x ∉ K, ∃ y ∈ K, G.Adj x y) :
    ∃ T ≤ G, T.IsTree ∧ ∀ x ∉ K, T.degree x = 1 := by
  let p (x : V) := if h : x ∈ K then x else (dom x h).choose
  have parent_ok (x : V) (hx : x ∉ K) : p x ∈ K ∧ G.Adj x (p x) := by
    simpa only [p,hx,↓reduceDIte] using (dom x hx).choose_spec
  let H : SimpleGraph V := {
    Adj := fun x y => G.Adj x y ∧ (x ∉ K → y = p x) ∧ (y ∉ K → x = p y)
    symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
    loopless := ⟨fun _ h => h.1.ne rfl⟩ }
  let lift : G.induce (K : Set V) →g H := {
    toFun := fun x => x.val
    map_rel' := fun {x y} e => ⟨e, fun h => (h x.property).elim, fun h => (h y.property).elim⟩ }
  have inside (x y : V) (hx : x ∈ K) (hy : y ∈ K) : H.Reachable x y :=
    (hc ⟨x,hx⟩ ⟨y,hy⟩).map lift
  have join (x : V) : ∃ q ∈ K, H.Reachable x q := by
    by_cases h : x ∈ K
    · exact ⟨x,h,.refl _⟩
    · obtain ⟨hq,e⟩ := parent_ok x h
      exact ⟨p x,hq,Adj.reachable (show H.Adj x (p x) from
        ⟨e,fun _ => rfl,fun hn => (hn hq).elim⟩)⟩
  have hconn : H.Connected := by
    refine {preconnected := ?_}
    intro x y
    obtain ⟨a,ha,xa⟩ := join x
    obtain ⟨b,hb,yb⟩ := join y
    exact xa.trans ((inside a b ha hb).trans yb.symm)
  obtain ⟨T,th,ht⟩ := hconn.exists_isTree_le
  refine ⟨T,th.trans (fun _ _ h => h.1),ht,?_⟩
  intro x hx
  have inc : T.neighborFinset x ⊆ {p x} := by
    intro q hq
    exact mem_singleton.mpr ((th (show T.Adj x q by simpa using hq)).2.1 hx)
  have up : T.degree x ≤ 1 := by simpa using card_le_card inc
  have pos := ht.connected.preconnected.degree_pos_of_nontrivial x
  omega

/-- A vertex can be a leaf of a spanning tree precisely when its deletion leaves a connected graph. -/
theorem leaf_possible [Nontrivial V] (G : SimpleGraph V) (hg : G.Connected) (v : V) :
    (∃ T≤G, T.IsTree ∧ T.degree v=1) ↔ (G.induce {v}ᶜ).Connected := by
  constructor
  · rintro ⟨T,sub,tree,one⟩
    exact (tree.connected.induce_compl_singleton_of_degree_eq_one one).mono (fun _ _ e => sub e)
  · intro conn
    let K : Finset V := {v}ᶜ
    have same : (K : Set V) = ({v} : Set V)ᶜ := by simp [K]
    obtain ⟨w,e⟩ := hg.preconnected.exists_adj_of_nontrivial v
    have dom (x : V) (out : x∉K) : ∃ y∈K,G.Adj x y := by
      have xv : x=v := by simpa [K] using out
      subst x
      exact ⟨w,by simpa [K] using e.ne.symm,e⟩
    obtain ⟨T,sub,tree,leaf⟩ := dominating_leaves G K (same ▸ conn) dom
    exact ⟨T,sub,tree,leaf v (by simp [K])⟩

omit [Fintype V] in
/-- A spanning tree can retain every edge incident with a specified vertex. -/
theorem retains_star (G : SimpleGraph V) (hg : G.Connected) (v : V) :
    ∃ T≤G, T.IsTree ∧ ∀ w, G.Adj v w → T.Adj v w := by
  let H := G ⊓ starGraph v
  obtain ⟨T,keep,sub,tree⟩ := hg.exists_isTree_le_of_le_of_isAcyclic (H:=H) inf_le_left
    ((isAcyclic_starGraph v).anti inf_le_right)
  exact ⟨T,sub,tree,fun w e => keep (show H.Adj v w from ⟨e,starGraph_center_adj e.ne⟩)⟩

end LeafEquality
end

noncomputable section
namespace LeafEquality
open SimpleGraph Finset
open scoped Classical
variable {V : Type*} [Fintype V] [Nontrivial V] {G : SimpleGraph V}

def bipartiteNumber (G : SimpleGraph V) :=
  (univ.filter (fun S : Finset V => ∃ c : V → Fin 2,
    ∀ x∈S, ∀ y∈S, G.Adj x y → c x ≠ c y)).sup Finset.card

/-- The complement of the low-degree part consists entirely of cut vertices. -/
def cutPartition (G : SimpleGraph V) (A : Finset V) : Prop :=
  G.IsBipartiteWith (A : Set V) (Aᶜ : Finset V) ∧
  (∀ a∈A, G.degree a≤2) ∧ (∀ b∉A, ¬(G.induce {b}ᶜ).Connected)

theorem order_bound (G : SimpleGraph V) (hg : G.Connected) :
    2*G.indepNum+1 ≤ Fintype.card V+maximumLeaves G := by
  obtain ⟨A,ha⟩ := G.exists_isNIndepSet_indepNum
  obtain ⟨T,sub,tree⟩ := hg.exists_isTree_le
  have bound := independent_bound tree A (fun x hx y hy ne adj => ha.isIndepSet hx hy ne (sub adj))
  have count := leaves_le sub tree
  rw [←ha.card_eq]
  omega

private theorem partition_forced (hg : G.Connected)
    (eq : Fintype.card V+maximumLeaves G=2*G.indepNum+1) : ∃ A, cutPartition G A := by
  obtain ⟨A,ha⟩ := G.exists_isNIndepSet_indepNum
  have every {T : SimpleGraph V} (sub : T≤G) (tree : T.IsTree) :
      T.IsBipartiteWith (A : Set V) (Aᶜ : Finset V) ∧
      (∀ a∈A, T.degree a≤2) ∧ (∀ v, T.degree v=1 → v∈A) := by
    apply equality_in_tree tree A (fun x hx y hy ne adj => ha.isIndepSet hx hy ne (sub adj))
    have bound := leaves_le sub tree
    rw [ha.card_eq]
    omega
  refine ⟨A,⟨⟨by rw [coe_compl]; exact disjoint_compl_right,?_⟩,?_,?_⟩⟩
  · intro x y e
    obtain ⟨T,sub,tree,keep⟩ := retains_star G hg x
    exact (every sub tree).1.mem_of_adj (keep y e)
  · intro a ha
    obtain ⟨T,sub,tree,keep⟩ := retains_star G hg a
    have inc : G.neighborFinset a⊆T.neighborFinset a := fun y hy =>
      (T.mem_neighborFinset a y).mpr (keep y ((G.mem_neighborFinset a y).mp hy))
    exact (show G.degree a ≤ T.degree a by simpa using card_le_card inc).trans ((every sub tree).2.1 a ha)
  · intro b hb conn
    obtain ⟨T,sub,tree,one⟩ := (leaf_possible G hg b).mpr conn
    exact hb ((every sub tree).2.2 b one)

private theorem partition_suffices (hg : G.Connected) {A : Finset V} (h : cutPartition G A) :
    Fintype.card V+maximumLeaves G=2*G.indepNum+1 := by
  obtain ⟨bip,low,cut⟩ := h
  have ind : G.IsIndepSet A := fun x hx y hy _ e => (mem_compl.mp (bip.mem_of_mem_adj hx e)) hy
  have small := ind.card_le_indepNum
  have bound := order_bound G hg
  obtain ⟨T,ht,hm⟩ := ((univ.filter (fun U : SimpleGraph V => U≤G ∧ U.IsTree))).exists_max_image
    (fun U => (leaves U).card) (by
      obtain ⟨U,sub,tr⟩ := hg.exists_isTree_le
      exact ⟨U,mem_filter.mpr ⟨mem_univ _,sub,tr⟩⟩)
  obtain ⟨sub,tr⟩ := (mem_filter.mp ht).2
  have maxim : maximumLeaves G≤(leaves T).card := Finset.sup_le hm
  have tbip : T.IsBipartiteWith (A : Set V) (Aᶜ : Finset V) := ⟨bip.disjoint,fun _ _ e => bip.mem_of_adj (sub e)⟩
  have graph : T.between (A : Set V) (Aᶜ : Finset V)=T :=
    le_antisymm between_le (fun x y e => ⟨e,tbip.mem_of_adj e⟩)
  have all : A.filter (fun a => T.degree a=1)=leaves T := by
    ext v
    simp only [leaves,mem_filter,mem_univ,true_and,and_iff_right_iff_imp]
    intro hv
    by_contra out
    exact cut v out ((leaf_possible G hg v).mp ⟨T,sub,tr,hv⟩)
  have zero : (∑ a ∈ A, (T.degree a-2))=0 := sum_eq_zero (fun a ha =>
    Nat.sub_eq_zero_of_le ((T.degree_le_of_le (v:=a) sub).trans (low a ha)))
  have count := tree_count tr A (fun x hx y hy ne e => ind hx hy ne (sub e))
  have edgeEq : (T.between (A : Set V) (Aᶜ : Finset V)).edgeFinset.card=T.edgeFinset.card :=
    congrArg Finset.card (edgeFinset_inj.mpr graph)
  rw [edgeEq,zero,all] at count
  have edges := tr.card_edgeFinset
  omega

/-- A characterization valid among all finite connected nontrivial graphs. -/
theorem order_equality_iff (G : SimpleGraph V) (hg : G.Connected) :
    Fintype.card V+maximumLeaves G=2*G.indepNum+1 ↔ ∃ A, cutPartition G A :=
  ⟨partition_forced hg,fun ⟨_,h⟩ => partition_suffices hg h⟩

/-- The equality question for Theorem 3 of DeLaViña and Waller on the full bipartite class. -/
theorem bipartite_equality_iff (G : SimpleGraph V) (hg : G.Connected) (hb : G.IsBipartite) :
    maximumLeaves G+bipartiteNumber G=2*G.indepNum+1 ↔ ∃ A, cutPartition G A := by
  have full : bipartiteNumber G=Fintype.card V := by
    obtain ⟨c⟩ := hb
    refine le_antisymm (Finset.sup_le (fun P _ => card_le_univ P)) ?_
    have mem : univ ∈ univ.filter (fun S : Finset V => ∃ c : V → Fin 2,
        ∀ x∈S, ∀ y∈S, G.Adj x y → c x ≠ c y) :=
      mem_filter.mpr ⟨mem_univ _,c,fun _ _ _ _ e => c.valid e⟩
    unfold bipartiteNumber
    simpa only [card_univ] using (le_sup (f:=Finset.card) mem)
  rw [full,Nat.add_comm (maximumLeaves G)]
  exact order_equality_iff G hg

#print axioms order_equality_iff
#print axioms bipartite_equality_iff
end LeafEquality
end
