import Rotations
namespace SignedWalk.Circle.Radix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

def offset (q : ℝ) : State := turn q * J⁻¹
lemma Jform (q : ℝ) : (offset q).val.1 = 2 * (2*q/(1+q^2))*((1-q^2)/(1+q^2)) := by
  change (act (act (half q) (half q)) (bar J)).val.1 = _
  dsimp [act,bar,half,J]
  ring

lemma square_offset (q : ℝ) :
    δ (offset q)^2 * (1+q^2)^2 = 2*(q^2+2*q-1)^2 := by
  rw [sq,Jform]
  have h : 0 < 1+q^2 := by positivity
  field_simp
  ring

theorem offset_budget (q : ℝ) (lo : Real.sqrt 2 - 1 < q) (hi : q ≤ 1) :
    0 < δ (offset q) ∧ δ (offset q) ≤ 6*(q-(Real.sqrt 2-1)) := by
  let r := Real.sqrt 2-1
  have hr : r^2 + 2*r = 1 := by
    unfold r
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  have hr0 : 0 < r := by
    unfold r
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num),Real.sqrt_nonneg (2:ℝ)]
  change r < q at lo
  have eq : q^2+2*q-1=(q-r)*(q+r+2) := by linarith
  have h : 0 < q^2+2*q-1 := by rw [eq]; exact mul_pos (by linarith) (by linarith)
  have ht := square_offset q
  have bp : 0 < δ (offset q) := by
    by_contra! hne
    have e : δ (offset q) = 0 := le_antisymm hne (nonneg _)
    rw [e] at ht
    nlinarith [sq_pos_of_pos h]
  refine ⟨bp,?_⟩
  have bs : q^2+2*q-1 ≤ 4*(q-r) := by
    rw [eq,mul_comm (4:ℝ)]
    exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have ha : δ (offset q)^2 ≤ 2*(q^2+2*q-1)^2 := by
    rw [←ht]
    exact le_mul_of_one_le_right (sq_nonneg _) (by nlinarith [sq_nonneg q, sq_nonneg (q^2)])
  change δ (offset q) ≤ 6*(q-r)
  nlinarith [mul_self_le_mul_self h.le bs]

lemma nonzero_power (a : State) (n : ℤ)
    (pos : 0 < δ a) (tiny : (n.natAbs:ℝ)*δ a ≤ 1) :
    a ^ n = 1 ↔ n = 0 := by
  constructor
  · intro hn
    by_contra bad
    have x := lower a n bad tiny
    rw [hn,δone] at x
    linarith
  · rintro rfl; simp

#print axioms offset_budget
#print axioms nonzero_power

end
end SignedWalk.Circle.Radix
