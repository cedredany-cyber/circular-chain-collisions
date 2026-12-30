/-
Real angular budget for every admissible code. In particular the
nonwrapped representatives lie in (0,π), so no absolute value is needed.
-/
import TrigCode

namespace SignedWalk.Circle.Radix.Trig
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
open Finset
open scoped Real

lemma sqrt_interval : 0 < Real.sqrt 2 - 1 ∧ Real.sqrt 2 - 1 < 1 := by
  have hh := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have he := Real.sqrt_nonneg (2:ℝ)
  constructor <;> nlinarith

theorem alpha_center : alpha (Real.sqrt 2 - 1) = π/2 := by
  let r := Real.sqrt 2 - 1
  have h : 1-r^2 = 2*r := by
    unfold r
    linarith only [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  have he : (Radix.half r).val.1 = (Radix.half r).val.2 := by
    dsimp [Radix.half]
    rw [h]
  have hc : Real.cos (alpha r) = 0 := by
    change (rot (alpha r)).val.1 = 0
    rw [← turn_rot]
    change (Radix.half r).val.1 * (Radix.half r).val.1 -
      (Radix.half r).val.2 * (Radix.half r).val.2 = 0
    rw [he,sub_self]
  have h0 := Real.arctan_pos.mpr sqrt_interval.1
  have h1 := Real.arctan_strictMono sqrt_interval.2
  rw [Real.arctan_one] at h1
  apply Real.strictAntiOn_cos.injOn
  · unfold alpha
    constructor <;> linarith
  · constructor <;> linarith [Real.pi_pos]
  · exact hc.trans Real.cos_pi_div_two.symm

lemma atan_lipschitz (x y : ℝ) :
    |Real.arctan y - Real.arctan x| ≤ |y-x| := by
  have hh : ∀ t ∈ (Set.univ : Set ℝ), ‖deriv Real.arctan t‖ ≤ 1 := by
    intro t _
    rw [Real.deriv_arctan,Real.norm_eq_abs]
    have ht : 0 < 1+t^2 := by positivity
    rw [abs_of_pos (one_div_pos.mpr ht),div_le_iff₀ ht]
    nlinarith
  have h := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun t _ => Real.differentiable_arctan t) hh convex_univ
    (Set.mem_univ x) (Set.mem_univ y)
  simpa only [Real.norm_eq_abs,one_mul] using h

lemma alpha_bound {s : ℝ} (hs : 0 < s) : 0 < alpha s ∧ alpha s ≤ 4*s := by
  have hh := atan_lipschitz 0 s
  rw [Real.arctan_zero,sub_zero,sub_zero,abs_of_pos hs,abs_of_pos (Real.arctan_pos.mpr hs)] at hh
  unfold alpha
  constructor <;> linarith [Real.arctan_pos.mpr hs]

lemma eta_bounds {q : ℝ} (h : Real.sqrt 2 - 1 < q) :
    0 < eta q ∧ eta q ≤ 4*(q-(Real.sqrt 2 - 1)) := by
  have h1 := Real.arctan_strictMono h
  have h2 := atan_lipschitz (Real.sqrt 2 - 1) q
  rw [abs_of_pos (sub_pos.mpr h),abs_of_pos (sub_pos.mpr h1)] at h2
  rw [eta,← alpha_center]
  unfold alpha
  constructor <;> linarith

theorem row_budget (s : ℝ) (rows : List Row) (m : ℕ) (hs : 0 < s)
    (hm : ∀ r ∈ rows, light m 8 r) :
    (∑ i ∈ range m, |rowsAngle s (rows.map (valAt i))|) ≤ 32*128/127*s := by
  induction rows generalizing s with
  | nil => simp [rowsAngle]; positivity
  | cons r rows ih =>
    have hv := ih (s/128) (by linarith) (fun u hu => hm u (by simp [hu]))
    have hr : ∑ i ∈ range m, |(r i:ℝ)| ≤ 8 := by
      have hh := hm r (by simp)
      unfold light at hh
      simp only [← Int.cast_abs,← Int.cast_sum]
      exact_mod_cast hh
    simp only [List.map_cons,rowsAngle]
    refine le_trans (sum_le_sum (fun i (_ : i ∈ range m) => abs_add_le _ _)) ?_
    have ha := alpha_bound hs
    simp only [abs_mul,abs_of_pos ha.1,sum_add_distrib,← sum_mul,valAt]
    linarith only [hv,mul_le_mul hr ha.2 ha.1.le (by norm_num)]

variable {V C W : Type} (A : Code V C W)
def tau (q : ℝ) := ∑ i ∈ range A.m, |theta A q i - π/2|

theorem total_budget {q : ℝ} (h : A.Admissible q) :
    tau A q < 3227 * A.s / 100 := by
  have he := eta_bounds h.left
  have eq (i : ℕ) :
      theta A q i - π/2 = eta q + rowsAngle A.s ((A.core++A.aux).map (valAt i)) := by
    unfold theta eta
    ring
  have hv := row_budget A.s (A.core++A.aux) A.m A.spos (A.book q h).weights
  have hm := mul_le_mul_of_nonneg_left he.2 (Nat.cast_nonneg (α:=ℝ) A.m)
  have f := h.fine
  unfold tau
  simp only [eq]
  refine lt_of_le_of_lt (sum_le_sum (fun i (_ : i ∈ range A.m) => abs_add_le _ _)) ?_
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,abs_of_pos he.1]
  linarith only [hv,hm,f,A.margin_small.2,A.spos]

theorem tiny {q : ℝ} (h : A.Admissible q) :
    tau A q < 1 / 10000 := by linarith [A.ssmall,total_budget A h]

theorem interval {q : ℝ} (h : A.Admissible q) {i : ℕ} (hi : i < A.m) :
    0 < theta A q i ∧ theta A q i < π := by
  have hh : |theta A q i - π/2| ≤ tau A q :=
    single_le_sum (f:=fun i => |theta A q i - π/2|) (fun _ _ => abs_nonneg _) (mem_range.mpr hi)
  obtain ⟨hl,hu⟩ := abs_lt.mp (hh.trans_lt (tiny A h))
  constructor <;> linarith only [hl,hu,Real.two_le_pi]

theorem actual_length {q : ℝ} (h : A.Admissible q) {i : ℕ} (hi : i < A.m) (R : ℝ) :
    R * Bars.chord ((A.book q h).rotations i) =
      2*R * Real.sin (theta A q i/2) := by
  obtain ⟨hl,hu⟩ := interval A h hi
  rw [rotation,chord_pos hl hu]
  ring

theorem error_sum (q : ℝ) (S : Finset ℕ) (x : Word) :
    error A q S x = ∑ i ∈ S, (sign x i:ℝ) * (theta A q i - π/2) := by
  simp only [mul_sub,sum_sub_distrib,signed_sum,←sum_mul,sigma,Int.cast_sum]
  ring

theorem error_bound (q : ℝ) (S : Finset ℕ) (x : Word) (hs : S ⊆ range A.m) :
    |error A q S x| ≤ tau A q := by
  rw [error_sum]
  apply le_trans (abs_sum_le_sum_abs _ _)
  have he (i : ℕ) : |(sign x i:ℝ)| = 1 := by
    unfold sign; split <;> simp
  simp only [abs_mul,he,one_mul]
  exact sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => abs_nonneg _)

theorem angular_chord {q : ℝ} (h : A.Admissible q) (i : ℕ) :
    ds ((A.book q h).rotations i) J = 2*|Real.sin ((theta A q i-π/2)/2)| := by
  rw [rotation,←rot_quarter]
  have e : ds (rot (theta A q i)) (rot (π/2)) =
      Bars.chord (rot (theta A q i-π/2)) := by
    rw [sub_eq_add_neg,rot_add,rot_neg]
    change ds _ _ = ds start (act (rot (theta A q i)) (bar (rot (π/2))))
    rw [← iso (rot (π/2)) start, Bars.act_start, Bars.swap,op _ (bar _), Bars.bar_act,
        Bars.act_start]
    exact symm _ _
  rw [e,chord]


lemma sin_abs (x : ℝ) : |Real.sin x| ≤ |x| := by
  have hh : ∀ t ∈ (Set.univ : Set ℝ), ‖deriv Real.sin t‖ ≤ 1 := by
    intro t _
    rw [Real.deriv_sin,Real.norm_eq_abs]
    exact Real.abs_cos_le_one t
  have h := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun t _ => Real.differentiable_sin t) hh convex_univ
    (Set.mem_univ 0) (Set.mem_univ x)
  simpa only [Real.sin_zero,sub_zero,Real.norm_eq_abs,one_mul] using h

theorem alpha_lower {s : ℝ} (hs : 0 < s) (h1 : s ≤ 1) : 2*s ≤ alpha s := by
  have h := (turnBounds s hs h1).1
  have e : δ (turn s) = Bars.chord (turn s) := symm _ _
  rw [e,turn_rot,chord] at h
  have hh := sin_abs (alpha s / 2)
  rw [abs_of_pos (show 0 < alpha s / 2 by linarith [(alpha_bound hs).1])] at hh
  linarith

#print axioms alpha_lower
#print axioms alpha_center
#print axioms atan_lipschitz
#print axioms alpha_bound
#print axioms eta_bounds
#print axioms total_budget
#print axioms interval
#print axioms actual_length
#print axioms error_bound
#print axioms angular_chord
end
end SignedWalk.Circle.Radix.Trig
