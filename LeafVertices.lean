-- Copyright 2026 Ronak Patel (Avon Labs)
-- SPDX-License-Identifier: Apache-2.0
module
public import LeafCount

@[expose] public section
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
