-- Copyright 2026 Ronak Patel (Avon Labs)
-- SPDX-License-Identifier: Apache-2.0
module
public import LeafVertices

@[expose] public section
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
