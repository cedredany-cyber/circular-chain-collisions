import DataProof
namespace SignedWalk.Circle.Radix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

open Finset
def axis (t : State) := t.val.1 * t.val.2 = 0
lemma axis_pow (n : ℤ) : axis (J ^ n) := by
  have a (k : ℕ) : axis (J ^ k) := by
    induction k with
    | zero => rw [pow_zero]; change (1:ℝ)*0=0; norm_num
    | succ k h =>
      rw [pow_succ]
      change (act (J^k) J).val.1 * (act (J^k) J).val.2 = 0
      unfold axis at h
      simp only [act,J,mul_zero,mul_one,zero_add,zero_sub,neg_mul]
      rw [mul_comm];exact neg_eq_zero.mpr h
  cases n with
  | ofNat k => simpa using a k
  | negSucc k =>
    change axis (bar (J^(k+1:ℕ)))
    simpa [axis,bar] using a (k+1)
lemma axial_zero (a : State) (ax : axis a) (tiny : δ a < 1) : a = 1 := by
  have r : 0 < a.val.1 := by nlinarith [sq a,nonneg a]
  have z := (mul_eq_zero.mp ax).resolve_left r.ne'
  have e : a.val.1 = 1 := by nlinarith [a.property]
  apply Subtype.ext; exact Prod.ext e z

lemma ideal_power (t : ℕ → State) (x : Word) (m : ℕ) :
    ideal (spins J t) x m = J ^ sigma (range m) x := by
  induction m with
  | zero => simp [ideal,sigma];rfl
  | succ m ih =>
    rw [ideal,ih]
    change sense J (x m) * J ^ sigma (range m) x = _
    rw [signs,mul_comm,←zpow_add]
    simp [sigma,sum_range_succ]

lemma Jstep (t : ℕ → State) (x : Word) (i : ℕ) :
    (ideal (spins J t) x (i+1)).val.1^2 = (ideal (spins J t) x i).val.2^2 ∧
    (ideal (spins J t) x (i+1)).val.2^2 = (ideal (spins J t) x i).val.1^2 := by
  rw [ideal]
  cases h : x i <;> simp [spins,act,sense,bar,J]

lemma odd_end (t : ℕ → State) (x : Word) (n : ℕ) :
    (ideal (spins J t) x (2*n+1)).val.1 = 0 := by
  have a : (ideal (spins J t) x (2*n)).val.2^2 = 0 := by
    induction n with
    | zero => simp [ideal,spins,start]
    | succ n ih =>
      rw [show 2*(n+1)=2*n+1+1 by omega,(Jstep t x (2*n+1)).2,(Jstep t x (2*n)).1,ih]
  nlinarith [(Jstep t x (2*n)).1]

namespace Input
variable (I : Input)
theorem block (u : Finset ℕ) (hu : u ⊆ range I.m) (x : Word) :
    (∏ i ∈ u, sense (I.rotations i) (x i)) = 1 ↔
      (∀ r ∈ I.rows, test u x r = 0) ∧ sigma u x = 0 := by
  unfold rotations
  rw [collect,mul_zpow,factor]
  change J ^ sigma u x * I.err u x = 1 ↔ _
  constructor
  · intro h
    have d : δ (J ^ sigma u x) < 1 := by
      have hh := rev (J ^ sigma u x) (I.err u x)
      rw [h,δone] at hh
      linarith [I.small_error x hu]
    rw [axial_zero _ (axis_pow _) d,one_mul] at h
    exact (I.cancel_iff x hu).mp h
  · intro h
    rw [(I.cancel_iff x hu).mpr h,h.2,zpow_zero,one_mul]

theorem returns (x : Word) {i j : ℕ} (h : i ≤ j) (hj : j ≤ I.m) :
    walk I.model x i = walk I.model x j ↔
    (∀ r ∈ I.rows, test (range j \ range i) x r = 0) ∧ sigma (range j \ range i) x = 0 := by
  have sub : range i ⊆ range j := range_mono h
  have incl : range j \ range i ⊆ range I.m := sdiff_subset.trans (range_mono hj)
  rw [← I.block _ incl]
  unfold model
  rw [product_walk, product_walk,←prod_sdiff sub]
  constructor
  · intro he; exact mul_right_cancel (he.symm.trans (one_mul _).symm)
  · intro eq;rw [eq,one_mul]

theorem path (x : Word) (n : ℕ) :
    walk I.model x n = ideal I.model x n * I.err (range n) x := by
  unfold model rotations err
  rw [endpoint,ideal_power]
#print axioms block
#print axioms returns
#print axioms path
end Input

end
end SignedWalk.Circle.Radix
