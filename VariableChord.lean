import AngleScale
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
Physical two-step chords and their angular stability. Signed turns
are composed as products of unit pairs. All angles here are in radians.
-/
namespace SignedWalk.Circle.VariableAngle
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open AngleScale
open scoped Real

def long (R a b : ℝ) := 2*R * Real.sin ((a+b)/2)
def short (R a b : ℝ) := 2*R * Real.sin (|a-b|/2)
def defect (a : ℝ) := |a - π/2|
def Valid (a : ℝ) : Prop := 0 < a ∧ a < π

lemma turn_distance (x y : ℝ) :
    ds (turn x) (turn y) = 2*|Real.sin ((x-y)/2)| := by
  apply deq _ _ _ (mul_nonneg (by norm_num) (abs_nonneg _))
  change (Real.cos x - Real.cos y)^2 + (Real.sin x - Real.sin y)^2 = _
  rw [mul_pow,sq_abs]
  have h := Real.cos_two_mul_eq_one_sub ((x-y)/2)
  rw [show 2*((x-y)/2)=x-y by ring,Real.cos_sub] at h
  linarith only [Real.cos_sq_add_sin_sq x,Real.cos_sq_add_sin_sq y,h]

lemma negative (a : ℝ) : bar (turn a) = turn (-a) := by
  apply Subtype.ext
  simp [bar,turn]

lemma signs_distance (x p q : State) :
    ds x (act q (act p x)) = ds p (bar q) := by
  rw [←iso (bar q),inverse,op (bar q) x,op p x,iso]
  exact symm _ _

lemma half_diff (a b : ℝ) (ha : Valid a) (hb : Valid b) :
    |Real.sin ((a-b)/2)| = Real.sin (|a-b|/2) := by
  have up : |a-b| < π := abs_lt.mpr ⟨by linarith [ha.1,hb.2],by linarith [ha.2,hb.1]⟩
  have h : 0 ≤ Real.sin (|a-b|/2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
  rcases le_total b a with hba|hab
  · rw [abs_of_nonneg (sub_nonneg.mpr hba)] at h ⊢
    exact abs_of_nonneg h
  · rw [abs_of_nonpos (sub_nonpos.mpr hab),neg_div,Real.sin_neg] at h ⊢
    exact abs_of_nonpos (neg_nonneg.mp h)

lemma long_short (R a b : ℝ) (hR : 0 < R) (ha : Valid a) (hb : Valid b) :
    short R a b < long R a b := by
  have sn := Real.sin_pos_of_pos_of_lt_pi (show 0 < (a+b)/2 by linarith [ha.1,hb.1])
    (by linarith [ha.2,hb.2])
  have hp := mul_pos (Real.sin_pos_of_pos_of_lt_pi ha.1 ha.2)
    (Real.sin_pos_of_pos_of_lt_pi hb.1 hb.2)
  have he : Real.sin ((a+b)/2)^2 - Real.sin ((a-b)/2)^2 = Real.sin a * Real.sin b := by
    have e := Real.cos_two_mul_eq_one_sub ((a+b)/2)
    have f := Real.cos_two_mul_eq_one_sub ((a-b)/2)
    rw [show 2*((a+b)/2)=a+b by ring,Real.cos_add] at e
    rw [show 2*((a-b)/2)=a-b by ring,Real.cos_sub] at f
    linarith
  unfold short long
  rw [←half_diff a b ha hb]
  apply mul_lt_mul_of_pos_left _ (by linarith)
  apply abs_lt.mpr
  constructor <;> nlinarith

/-- The order of the lengths is determined by equality of the two signs.
No restriction to acute or near-quarter turns is needed. -/
theorem signed_chord {R a b : ℝ} (hR : 0 < R) (ha : Valid a) (hb : Valid b)
    (x : State) (u v : Bool) :
    d (Bars.embed R x)
        (Bars.embed R (act (sense (turn b) v) (act (sense (turn a) u) x))) =
      if u = v then long R a b else short R a b := by
  rw [Bars.d_embed hR.le,signs_distance]
  have hs : 0 < Real.sin ((a+b)/2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [ha.1,hb.1]) (by linarith [ha.2,hb.2])
  cases u <;> cases v
  · simp only [sense,Bool.false_eq_true,ite_false,neg_neg,negative,turn_distance,ite_true,long]
    rw [show (-a-b)/2 = -((a+b)/2) by ring,Real.sin_neg,abs_neg,abs_of_pos hs]
    ring
  · simp only [sense,Bool.false_eq_true,ite_false,ite_true,negative,turn_distance,short]
    rw [show (-a - -b)/2 = -((a-b)/2) by ring,Real.sin_neg,abs_neg,half_diff a b ha hb]
    ring
  · simp only [sense,Bool.false_eq_true,ite_false,ite_true,Bool.true_eq_false,barbar,turn_distance,short]
    rw [half_diff a b ha hb]
    ring
  · simp only [sense,ite_true,negative,turn_distance,long,sub_neg_eq_add,abs_of_pos hs]
    ring

#print axioms turn_distance
#print axioms long_short
#print axioms signed_chord

/-- Two local angular errors replace the global sum in the sharper bound. -/
theorem long_lower {R : ℝ} (hR : 0 < R) (a b : ℝ) :
    R*(2-(defect a + defect b)) ≤ long R a b := by
  have hs := Real.abs_sin_sub_sin_le ((a+b)/2) (π/2)
  rw [Real.sin_pi_div_two,show (a+b)/2-π/2 = ((a-π/2)+(b-π/2))/2 by ring,
      abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at hs
  have hu := abs_add_le (a-π/2) (b-π/2)
  have he : 2-(defect a + defect b) ≤ 2*Real.sin ((a+b)/2) := by
    unfold defect
    linarith [(abs_le.mp hs).1]
  unfold long
  linarith only [mul_le_mul_of_nonneg_left he hR.le]

theorem short_upper {R : ℝ} (hR : 0 < R) (a b : ℝ) :
    short R a b ≤ R*(defect a + defect b) := by
  have hs := Real.sin_le (show 0 ≤ |a-b|/2 by positivity)
  have hu : |a-b| ≤ defect a + defect b := by
    unfold defect
    rw [show a-b = (a-π/2)+(π/2-b) by ring]
    exact (abs_add_le _ _).trans (by rw [abs_sub_comm (π/2) b])
  have he : 2 * Real.sin (|a-b|/2) ≤ defect a + defect b := by linarith
  unfold short
  linarith only [mul_le_mul_of_nonneg_left he hR.le]

theorem near_bounds {R ε a b : ℝ} (hR : 0 < R)
    (near : 2*ε/R + (defect a + defect b) < 1) :
    short R a b + 2*ε < R ∧ R < long R a b - 2*ε := by
  have hs := (div_lt_iff₀ hR).mp (lt_sub_iff_add_lt.mpr near)
  constructor
  · linarith only [short_upper hR a b,hs]
  · linarith only [long_lower hR a b,hs]

#print axioms near_bounds

end
end SignedWalk.Circle.VariableAngle

