import AngleScale
import IntegerBars
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/- Real angles for the integer rotation code. -/
namespace SignedWalk.Circle.Radix.Trig
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
open Finset
open scoped Real

abbrev rot := AngleScale.turn
def alpha (s : ℝ) := 4 * Real.arctan s

lemma rot_add (a b : ℝ) : rot (a+b) = rot a * rot b := by
  change rot (a+b) = act (rot a) (rot b)
  apply Subtype.ext
  exact Prod.ext (Real.cos_add a b) (Real.sin_add a b)

lemma rot_neg (a : ℝ) : rot (-a) = (rot a)⁻¹ := by
  change rot (-a) = bar (rot a)
  apply Subtype.ext
  exact Prod.ext (Real.cos_neg a) (Real.sin_neg a)

@[simp] lemma rot_zero : rot 0 = 1 := by
  change rot 0 = start
  apply Subtype.ext
  simp [rot,AngleScale.turn,start]

lemma rot_nat (n : ℕ) (a : ℝ) : rot (n*a) = (rot a)^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ,add_mul,one_mul,rot_add,ih,pow_succ]

lemma rot_int (n : ℤ) (a : ℝ) : rot (n*a) = (rot a)^n := by
  cases n with
  | ofNat n => simpa using rot_nat n a
  | negSucc n =>
    rw [Int.cast_negSucc,neg_mul,rot_neg]
    simpa using congrArg Inv.inv (rot_nat (n+1) a)

lemma rot_quarter : rot (π/2) = J := by
  apply Subtype.ext
  exact Prod.ext Real.cos_pi_div_two Real.sin_pi_div_two

theorem half_rot (s : ℝ) : Radix.half s = rot (alpha s / 2) := by
  have hh : 0 ≤ 1+s^2 := by positivity
  rw [show alpha s / 2 = 2 * Real.arctan s by unfold alpha; ring]
  apply Subtype.ext
  apply Prod.ext
  · change (1-s^2)/(1+s^2) = Real.cos (2 * Real.arctan s)
    rw [Real.cos_two_mul',Real.sin_arctan,Real.cos_arctan,div_pow,div_pow,
      Real.sq_sqrt hh,← sub_div,one_pow]
  · change 2*s/(1+s^2) = Real.sin (2 * Real.arctan s)
    rw [Real.sin_two_mul,Real.sin_arctan,Real.cos_arctan,← mul_div_assoc 2 s,
      div_mul_div_comm,← pow_two,Real.sq_sqrt hh,mul_one]

theorem turn_rot (s : ℝ) : Radix.turn s = rot (alpha s) := by
  rw [Radix.turn,half_rot,← rot_add,add_halves]

theorem chord (a : ℝ) : Bars.chord (rot a) = 2 * |Real.sin (a/2)| := by
  have hh : rot a = act (rot (a/2)) (rot (a/2)) := by
    change rot a = rot (a/2) * rot (a/2)
    rw [← rot_add,add_halves]
  rw [hh,Bars.half_chord]
  rfl

theorem chord_pos {a : ℝ} (ha : 0 < a) (hb : a < π) :
    Bars.chord (rot a) = 2 * Real.sin (a/2) := by
  rw [chord,abs_of_pos (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))]

/-- Row weights in their prescribed order with geometrically decaying scale. -/
def rowsAngle : ℝ → List ℤ → ℝ
  | _, [] => 0
  | s, n::l => (n:ℝ)*alpha s + rowsAngle (s/128) l

theorem step_rot (s : ℝ) (l : List ℤ) (a : ℝ) :
    step s l (rot a) = rot (a + rowsAngle s l) := by
  induction l generalizing s with
  | nil => simp [step,rowsAngle]
  | cons n l ih =>
    rw [step,ih,turn_rot,← rot_int,← rot_add,rowsAngle,add_left_comm]

theorem rot_prod (S : Finset ℕ) (u : ℕ → ℝ) :
    ∏ i ∈ S, rot (u i) = rot (∑ i ∈ S,u i) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S h ih => rw [prod_insert h,sum_insert h,ih,rot_add]

variable {V C W : Type} (A : Code V C W)
def theta (q : ℝ) (i : ℕ) :=
  alpha q + rowsAngle A.s ((A.core ++ A.aux).map (valAt i))

def eta (q : ℝ) := alpha q - π/2

def error (q : ℝ) (S : Finset ℕ) (x : Word) :=
  (sigma S x:ℝ) * eta q + rowsAngle A.s ((A.core ++ A.aux).map (test S x))

theorem rotation {q : ℝ} (h : A.Admissible q) (i : ℕ) :
    (A.book q h).rotations i = rot (theta A q i) := by
  change step A.s ((A.core ++ A.aux).map (valAt i)) (J * offset q) = _
  rw [IntegerBars.initial,turn_rot,step_rot]
  rfl

theorem signed {q : ℝ} (h : A.Admissible q) (S : Finset ℕ) (x : Word) :
    ∏ i ∈ S, sense ((A.book q h).rotations i) (x i) =
      rot (∑ i ∈ S,(sign x i:ℝ) * theta A q i) := by
  rw [← rot_prod]
  exact prod_congr rfl fun i _ => by rw [signs,rotation,rot_int]

theorem signed_rows (s : ℝ) (l : List Row) (S : Finset ℕ) (x : Word) :
    ∑ i ∈ S, (sign x i:ℝ) * rowsAngle s (l.map (valAt i)) =
      rowsAngle s (l.map (test S x)) := by
  induction l generalizing s with
  | nil => simp [rowsAngle]
  | cons r l ih =>
    simp only [List.map_cons,rowsAngle,mul_add,sum_add_distrib,ih]
    congr 1
    unfold test valAt
    rw [Int.cast_sum,sum_mul]
    exact sum_congr rfl fun i _ => by rw [Int.cast_mul];ring

theorem signed_sum (q : ℝ) (S : Finset ℕ) (x : Word) :
    ∑ i ∈ S, (sign x i:ℝ) * theta A q i =
       (sigma S x:ℝ) * (π/2) + error A q S x := by
  simp only [theta,mul_add,sum_add_distrib,signed_rows,error,eta,←sum_mul,sigma,Int.cast_sum]
  ring

theorem offset_rot (q : ℝ) : offset q = rot (eta q) := by
  unfold offset eta
  rw [sub_eq_add_neg,rot_add,rot_neg,rot_quarter,turn_rot]

theorem error_rot {q : ℝ} (h : A.Admissible q) (S : Finset ℕ) (x : Word) :
    (A.book q h).err S x = rot (error A q S x) := by
  change step A.s ((A.core ++ A.aux).map (test S x)) (offset q ^ sigma S x) = _
  rw [offset_rot,← rot_int,step_rot]
  rfl

open IntegerBars in
theorem rows_half (s : ℝ) (hs : Rational s) (l : List ℤ) :
    Point (rot (rowsAngle s l/2)) := by
  induction l generalizing s with
  | nil =>
    rw [rowsAngle,zero_div,rot_zero]
    exact ⟨rat_one,rat_zero⟩
  | cons n l ih =>
    rw [rowsAngle,add_div,mul_div_assoc,rot_add,rot_int,← half_rot]
    exact ((half_point hs).zpow _).mul (ih _ (hs.div ⟨128,by norm_num⟩))

open IntegerBars in
theorem rational_half (q : ℚ) (i : ℕ) :
    Rational (Real.cos (theta A q i/2)) ∧ Rational (Real.sin (theta A q i/2)) := by
  change Point (rot (theta A q i/2))
  rw [theta,add_div,rot_add,← half_rot]
  exact (half_point (rat_cast q)).mul (rows_half _ (rat_s A) _)

theorem signed_cos {q : ℝ} (h : A.Admissible q) (S : Finset ℕ) (x : Word) :
    ((A.book q h).err S x).val.1 = Real.cos (error A q S x) := by
  rw [error_rot]
  rfl

theorem cos_test {q : ℝ} (h : A.Admissible q) (x : Word) :
    1-(A.book q h).γ^2/8 < Real.cos (error A q (range A.m) x) ↔
      (A.book q h).good x := by
  rw [← signed_cos A h]
  exact (A.book q h).predicate x

#print axioms half_rot
#print axioms turn_rot
#print axioms rotation
#print axioms signed
#print axioms signed_sum
#print axioms error_rot
#print axioms rational_half
#print axioms chord_pos
#print axioms cos_test
end
end SignedWalk.Circle.Radix.Trig
