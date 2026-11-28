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
