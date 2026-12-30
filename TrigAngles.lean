/-
Finite-sum form of the exact signed real angles in the manuscript.
The row index starts at zero.
-/
import TrigBounds

namespace SignedWalk.Circle.Radix.Trig
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
open Finset
open scoped Real

theorem finite_sum (s : ℝ) (l : List ℤ) :
    rowsAngle s l =
      ∑ j : Fin l.length, (l.get j : ℝ) * alpha (s/128^j.val) := by
  induction l generalizing s with
  | nil => simp [rowsAngle]
  | cons n l ih =>
    change _ = ∑ j : Fin (l.length + 1), ((n::l).get j : ℝ) * alpha (s/128^j.val)
    rw [rowsAngle,ih,Fin.sum_univ_succ]
    simp only [List.get_cons_zero,Fin.val_zero,Fin.val_succ,
      pow_zero,div_one,pow_succ',div_div]
    rfl

variable {V C W : Type} (A : Code V C W)
def den (j : ℕ) := 1000000 * ((A.m:ℝ)+1) * 128^j

theorem theta_formula (q : ℝ) (i : ℕ) :
    let l := (A.core++A.aux).map (valAt i)
    theta A q i = 4*Real.arctan q +
        ∑ j : Fin l.length, (l.get j : ℝ) * (4*Real.arctan (1/den A j.val)) := by
  simp only [theta,finite_sum,alpha,Code.s,div_div,den]

theorem error_formula (q : ℝ) (S : Finset ℕ) (x : Word) :
    let l := (A.core++A.aux).map (test S x)
    error A q S x = (sigma S x:ℝ) * (4*Real.arctan q - π/2) +
        ∑ j : Fin l.length, (l.get j : ℝ) * (4*Real.arctan (1/den A j.val)) := by
  simp only [error,eta,finite_sum,alpha,Code.s,div_div,den]

theorem real_endpoint {q : ℝ} (h : A.Admissible q) (x : Word) (n : ℕ) :
    walk (A.book q h).model x n =
    rot ((sigma (range n) x:ℝ)*(π/2)+error A q (range n) x) := by
  unfold Input.model
  rw [product_walk,signed,signed_sum]

theorem encoded_sines {q : ℝ} (h : A.Admissible q) (S : Finset ℕ) (x : Word) :
    ((A.book q h).err S x).val =
    (Real.cos (error A q S x),Real.sin (error A q S x)) := by
  rw [error_rot]
  rfl

theorem eta_fine {q : ℝ} (h : A.Admissible q) (hm : 0 < A.m) :
    0 < (A.m:ℝ)*eta q ∧ (A.m:ℝ)*eta q < A.margin / 100 := by
  obtain ⟨hl,hu⟩ := eta_bounds h.left
  have hh : (0:ℝ) < A.m := Nat.cast_pos.mpr hm
  exact ⟨mul_pos hh hl,by
    linarith only [mul_le_mul_of_nonneg_left hu hh.le,h.fine,A.margin_small.1]⟩

theorem error_zero_iff {q : ℝ} (h : A.Admissible q) (S : Finset ℕ) (x : Word)
    (hs : S ⊆ range A.m) :
    error A q S x = 0 ↔
      (∀ r ∈ A.core++A.aux, test S x r=0) ∧ sigma S x=0 := by
  refine Iff.trans ?_ ((A.book q h).cancel_iff x hs)
  rw [error_rot]
  constructor
  · intro he
    rw [he,rot_zero]
  · intro he
    have hu := (error_bound A q S x hs).trans_lt (tiny A h)
    have hh := abs_lt.mp hu
    have hr : Real.sin (error A q S x) = Real.sin 0 := by
      rw [Real.sin_zero]
      exact congrArg (fun z : State => z.val.2) he
    exact Real.strictMonoOn_sin.injOn
      (by constructor <;> linarith [hh.1,hh.2,Real.two_le_pi])
      (by constructor <;> linarith [Real.pi_pos]) hr

#print axioms finite_sum
#print axioms theta_formula
#print axioms error_formula
#print axioms real_endpoint
#print axioms encoded_sines
#print axioms eta_fine
#print axioms error_zero_iff
end
end SignedWalk.Circle.Radix.Trig
