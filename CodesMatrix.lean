/-
Position-indexed integer matrix, with repeated literals merged exactly.
-/
import Codes
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace Codes
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {V C W : Type} {m : ℕ} {o : ℕ → Label V C}

def Ordered (m : ℕ) (o : ℕ → Label V C) := ∀ a, ∃! i, i < m ∧ o i = a
def delta (a : Label V C) : Word V C := by
  classical
  exact fun b => if a = b then 1 else 0
def col (φ : C → Clause V) (o : ℕ → Label V C) (r : Row V C) (i : ℕ) :=
  row φ (delta (o i)) r
def outCol (view : W → V) (o : ℕ → Label V C) (j : W) (i : ℕ) :=
  output view (delta (o i)) j

lemma Ordered.inj (h : Ordered m o) {i j : ℕ} (hi : i < m) (hj : j < m)
    (he : o i = o j) : i = j := by
  obtain ⟨k,_,hu⟩ := h (o j)
  exact (hu i ⟨hi,he⟩).trans (hu j ⟨hj,rfl⟩).symm

lemma eval_delta (h : Ordered m o) (w : Word V C) (a : Label V C) :
    (∑ i ∈ Finset.range m, delta (o i) a * w (o i)) = w a := by
  classical
  obtain ⟨j,⟨hj,he⟩,hu⟩ := h a
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr hj)]
  · simp [delta,he]
  · intro i hi hne
    have hn : o i ≠ a := fun e => hne (hu i ⟨Finset.mem_range.mp hi,e⟩)
    simp [delta,hn]

theorem row_as_sum (h : Ordered m o) (φ : C → Clause V) (w : Word V C) (r : Row V C) :
    row φ w r = ∑ i ∈ Finset.range m, col φ o r i * w (o i) := by
  cases r <;> simp only [col,row,add_mul,sub_mul,mul_assoc,Finset.sum_add_distrib,
    Finset.sum_sub_distrib,← Finset.mul_sum,eval_delta h]

theorem output_as_sum (h : Ordered m o) (view : W → V) (w : Word V C) (j : W) :
    output view w j = ∑ i ∈ Finset.range m, outCol view o j i * w (o i) := by
  simp only [outCol,output,add_mul,Finset.sum_add_distrib,eval_delta h]

def pol (z : ℤ) := if z < 0 then (-1 : ℤ) else 1
lemma pol_le (z : ℤ) : -1 ≤ pol z ∧ pol z ≤ 1 := by unfold pol; split <;> omega
lemma abs_pol (z : ℤ) : |z| = z * pol z := by
  unfold pol
  split
  · rw [abs_of_neg (by assumption)];ring
  · rw [abs_of_nonneg (by omega)];ring

theorem col_norm (h : Ordered m o) (φ : C → Clause V) (r : Row V C) :
    (∑ i ∈ Finset.range m, |col φ o r i|) ≤ 8 := by
  let w : Word V C := fun a => pol (row φ (delta a) r)
  calc
    _ = ∑ i ∈ Finset.range m, col φ o r i * w (o i) :=
      Finset.sum_congr rfl fun _ _ => abs_pol _
    _ = row φ w r := (row_as_sum h φ w r).symm
    _ ≤ 8 := (row_bound φ (w := w) (fun _ => pol_le _) r).2

theorem outCol_norm (h : Ordered m o) (view : W → V) (j : W) :
    (∑ i ∈ Finset.range m, |outCol view o j i|) ≤ 2 := by
  let w : Word V C := fun a => pol (output view (delta a) j)
  calc
    _ = ∑ i ∈ Finset.range m, outCol view o j i * w (o i) :=
      Finset.sum_congr rfl fun _ _ => abs_pol _
    _ = output view w j := (output_as_sum h view w j).symm
    _ ≤ 2 := add_le_add (pol_le _).2 (pol_le _).2

def restrict (o : ℕ → Label V C) (l u : ℕ) : Label V C → Bool :=
  fun a => by classical exact decide (∃ i : ℕ, l ≤ i ∧ i < u ∧ o i = a)

lemma in_restrict (h : Ordered m o) {u : ℕ} (hu : u ≤ m) (l : ℕ) {i : ℕ} (hi : i < m) :
    restrict o l u (o i) = true ↔ l ≤ i ∧ i < u := by
  simp only [restrict,decide_eq_true_eq]
  constructor
  · rintro ⟨j,hj,hju,e⟩
    have eq := h.inj (lt_of_lt_of_le hju hu) hi e
    subst j;exact ⟨hj,hju⟩
  · intro e; exact ⟨i,e.1,e.2,rfl⟩

theorem mask_as_sum (h : Ordered m o) (φ : C → Clause V) (w : Word V C) (r : Row V C)
    (l u : ℕ) (hu : u ≤ m) :
    row φ (mask w (restrict o l u)) r =
      ∑ i ∈ Finset.range m, if l ≤ i ∧ i < u then col φ o r i * w (o i) else 0 := by
  rw [row_as_sum h]
  refine Finset.sum_congr rfl fun i hi => ?_
  simp only [mask,in_restrict h hu l (Finset.mem_range.mp hi),mul_ite,mul_zero]

theorem mask_output_as_sum (h : Ordered m o) (view : W → V) (w : Word V C) (j : W)
    (l u : ℕ) (hu : u ≤ m) :
    output view (mask w (restrict o l u)) j =
      ∑ i ∈ Finset.range m, if l ≤ i ∧ i < u then outCol view o j i * w (o i) else 0 := by
  rw [output_as_sum h]
  refine Finset.sum_congr rfl fun i hi => ?_
  simp only [mask,in_restrict h hu l (Finset.mem_range.mp hi),mul_ite,mul_zero]

#print axioms Codes.col_norm
#print axioms Codes.outCol_norm
#print axioms Codes.row_as_sum
#print axioms Codes.output_as_sum
#print axioms Codes.mask_as_sum
#print axioms Codes.mask_output_as_sum
end
end Codes

