/-
Concrete total and block sums over every position-indexed ordering.
A zero-sum block criterion is expressed entirely in terms of the column matrices.
-/
import CodesMatrix
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Max

namespace Codes
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {V C W : Type} {m : ℕ} {o : ℕ → Label V C}

/-- Any complete order gives the same total. This identifies the constraint check
    with the physical sum over all labels, rather than a list of representatives. -/
lemma sum_ref [Fintype V] [Fintype C] (h : Ordered m o) {φ : C → Clause V}
    {w : Word V C} (hc : Checks φ w) :
    (∑ i ∈ Finset.range m, w (o i)) = w none := by
  classical
  have he : (∑ i ∈ Finset.range m, w (o i)) = ∑ a, w a := by
    refine Finset.sum_bij (fun i _ => o i) (fun _ _ => Finset.mem_univ _)
      (fun i hi j hj eq => h.inj (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) eq) ?_ (fun _ _ => rfl)
    intro a _
    obtain ⟨i,⟨hi,ha⟩,_⟩ := h a
    exact ⟨i,Finset.mem_range.mpr hi,ha⟩
  rw [he,Fintype.sum_option,Fintype.sum_prod_type]
  have h0 (a : Cell V C) : ∑ p : Bool, w (some (a,p)) = 0 := by
    rw [Fintype.sum_bool]
    have := hc (.pair a)
    simp only [row,T,F] at this
    omega
  simp only [h0,Finset.sum_const_zero,add_zero]

theorem total_as_sum [Fintype V] [Fintype C] (h : Ordered m o) {φ : C → Clause V}
    {w : Word V C} (hc : Checks φ w) (cells : List (Cell V C)) :
    total cells w = ∑ i ∈ Finset.range m, w (o i) := by
  rw [total_ref hc,sum_ref h hc]

def BlockZero (φ : C → Clause V) (view : W → V) (o : ℕ → Label V C) (m l u : ℕ)
    (w : Word V C) : Prop :=
  (∀ r, (∑ i ∈ Finset.range m, if l ≤ i ∧ i < u then col φ o r i * w (o i) else 0) = 0) ∧
  (∀ j, (∑ i ∈ Finset.range m, if l ≤ i ∧ i < u then outCol view o j i * w (o i) else 0) = 0) ∧
  (∑ i ∈ Finset.range m, if l ≤ i ∧ i < u then w (o i) else 0) = 0

theorem block_iff [Fintype V] [Fintype C] (h : Ordered m o) (φ : C → Clause V)
    (view : W → V) (cells : List (Cell V C)) (w : Word V C) (l u : ℕ) (hu : u ≤ m) :
    BlockZero φ view o m l u w ↔ Returns φ view cells w (restrict o l u) := by
  have ht (hc : Checks φ (mask w (restrict o l u))) :
      total cells (mask w (restrict o l u)) =
        ∑ i ∈ Finset.range m, if l ≤ i ∧ i < u then w (o i) else 0 := by
    rw [total_as_sum h hc]
    refine Finset.sum_congr rfl fun i hi => ?_
    simp only [mask,in_restrict h hu l (Finset.mem_range.mp hi)]
  constructor
  · rintro ⟨hc,ho,hs⟩
    have hcc : Checks φ (mask w (restrict o l u)) := by
      intro r
      rw [mask_as_sum h φ w r l u hu,hc]
    refine ⟨hcc,fun j => ?_,(ht hcc).trans hs⟩
    rw [mask_output_as_sum h view w j l u hu,ho]
  · rintro ⟨hc,ho,hs⟩
    refine ⟨fun r => ?_,fun j => ?_,(ht hc).symm.trans hs⟩
    · rw [← mask_as_sum h φ w r l u hu,hc]
    · rw [← mask_output_as_sum h view w j l u hu,ho]

#print axioms Codes.sum_ref
#print axioms Codes.block_iff
end
end Codes
