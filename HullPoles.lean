import HullLift
import Bars
namespace SignedWalk.Circle.Hull
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

theorem poles_step (w : State) (k : ℕ) :
    lap (k+2) (poles (k+2) (Bars.simplex w (k+2))) =
      (1-w.val.1)*w.val.2^(k+1) * lap (k+1) (poles (k+1) (Bars.simplex w (k+1))) := by
  let M := poles (k+2) (Bars.simplex w (k+2))
  have z : ∀ j, M 0 (j+1) = 0 := by
    intro j
    have ne : k+1-j ≠ k+2 := by omega
    unfold M poles
    rw [Bars.simplex,Bars.simplex]
    simp [ne,Bars.base]
  have first : M 0 0 = 1-w.val.1 := by
    unfold M poles
    rw [Bars.simplex,Bars.simplex]
    simp [Bars.apex,Bars.base]
  have minorEq : minor M 0 = fun i j =>
      w.val.2 * poles (k+1) (Bars.simplex w (k+1)) i j := by
    funext i j
    have ne : k+2-(j+1) ≠ k+2 := by omega
    have h : k+2-1-(i+1) ≠ k+1 := by omega
    unfold minor M poles
    simp only [Nat.not_lt_zero, ite_false]
    rw [Bars.simplex,Bars.simplex]
    simp only [ne,h,↓reduceIte,Bars.base,show (0:ℕ) ≠ k+2 by omega]
    rw [show k+2-1-(i+1)=k+1-1-i by omega,show k+2-(j+1)=k+1-j by omega]
    ring
  change lap (k+2) M = _
  rw [lap_one _ _ z,first,minorEq,lap_scale,mul_assoc]

theorem poles_pos (w : State) (hc : w.val.1 < 0) (hs : 0 < w.val.2) (k : ℕ) :
    0 < lap (k+1) (poles (k+1) (Bars.simplex w (k+1))) := by
  induction k with
  | zero => norm_num [lap,alt,poles,Bars.simplex]
  | succ k ih =>
    rw [poles_step]
    exact mul_pos (mul_pos (by linarith) (pow_pos hs _)) ih

def scaledPoles (w : State) (k : ℕ) (H : ℝ) : ℕ → Vec :=
  fun i j => H * Bars.simplex w k i j

theorem scaled_det (w : State) (k : ℕ) (H : ℝ) :
    lap k (poles k (scaledPoles w k H)) =
      H^k * lap k (poles k (Bars.simplex w k)) := by
  rw [← lap_scale]
  congr 1
  funext i j
  unfold poles scaledPoles
  ring

theorem concrete_factor_pos (w : State) (hc : w.val.1 < 0) (hs : 0 < w.val.2)
    (k : ℕ) : 0 < factor k (scaledPoles w k 252) := by
  apply factor_pos
  rw [scaled_det]
  cases k with
  | zero => norm_num [lap]
  | succ k => exact (mul_pos (pow_pos (by norm_num) _) (poles_pos w hc hs k)).ne'

#print axioms poles_step
#print axioms scaled_det
#print axioms concrete_factor_pos
end
end SignedWalk.Circle.Hull
