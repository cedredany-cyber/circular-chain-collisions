import IntegerBars
namespace SignedWalk.Circle.Radix.Size
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
open IntegerBars
variable {V C W : Type} (A : Code V C W)

def Jn := (A.core++A.aux).length
def den := 1000000*(A.m+1)*128^(Jn A)
def Dstar := 1000*A.m*den A

lemma after_exact {α : Type} (l : List α) (s : ℝ) :
    after s l = s / 128^l.length := by
  induction l generalizing s with
  | nil => simp [after]
  | cons a l ih =>
    rw [after, ih, List.length_cons, pow_succ]
    field_simp

lemma den_pos : 0 < den A := by unfold den;positivity
lemma margin : A.margin * den A = 1 := by
  rw [Code.margin,after_exact,Code.s,den,Jn]
  push_cast
  field_simp

lemma gamma {q : ℝ} (h : A.Admissible q) :
    (den A : ℝ) * (A.book q h).γ = (↑(128*128^A.aux.length : ℕ) : ℝ) := by
  change _ * (128*after A.s A.core) = _
  rw [after_exact,Code.s,den,Jn,List.length_append,pow_add]
  push_cast
  field_simp

/-- An admissible rational point from a single rounded offset. -/
theorem rounded (hm : 0 < A.m) :
    ∃ p : ℕ, p ≤ Dstar A ∧ A.Admissible ((p:ℝ)/(Dstar A:ℝ)) := by
  let a := Real.sqrt 2 - 1
  have hc : 0 ≤ a := by
    unfold a
    nlinarith [Real.sqrt_nonneg 2,Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  have lt : a < 1 := by
    unfold a
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  let d : ℝ := Dstar A
  have dp : 0 < d := Nat.cast_pos.mpr (by unfold Dstar; exact Nat.mul_pos (Nat.mul_pos (by decide) hm) (den_pos A))
  let p := ⌊d*a⌋₊+1
  have lo : d*a < (p:ℝ) := by simpa [p] using Nat.lt_floor_add_one (d*a)
  have hi : (p:ℝ) ≤ d*a+1 := by
    simpa [p] using add_le_add_left (Nat.floor_le (mul_nonneg dp.le hc)) (1:ℝ)
  have le : p ≤ Dstar A := by
    exact Nat.succ_le_of_lt (Nat.floor_lt (mul_nonneg dp.le hc) |>.mpr
      (show d*a < d from by nlinarith))
  refine ⟨p,le,?_⟩
  change A.Admissible ((p:ℝ)/d)
  refine ⟨(lt_div_iff₀ dp).mpr (by rw [mul_comm];exact lo),
    (div_le_iff₀ dp).mpr (by rw [one_mul]; exact Nat.cast_le.mpr le),?_⟩
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < den A from Nat.cast_pos.mpr (den_pos A))
  rw [margin]
  change 1000*(A.m:ℝ)*((p:ℝ)/d-a)*(den A:ℝ) ≤ 1
  have eq : d = 1000*(A.m:ℝ)*(den A:ℝ) := by simp [d,Dstar]
  calc
    _ = d*((p:ℝ)/d-a) := by rw [eq];ring
    _ = (p:ℝ)-d*a := by rw [mul_sub,mul_div_cancel₀ _ dp.ne']
    _ ≤ 1 := by linarith

lemma den_bound : den A ≤ 2^(20+A.m+7*Jn A) := by
  rw [den,pow_add,pow_add,pow_mul]
  exact Nat.mul_le_mul (Nat.mul_le_mul (by decide) (Nat.lt_two_pow_self)) (by norm_num)

lemma star_bound : Dstar A ≤ 2^(30+2*A.m+7*Jn A) := by
  rw [show 30+2*A.m+7*Jn A = (10+A.m)+(20+A.m+7*Jn A) by omega,pow_add]
  refine Nat.mul_le_mul ?_ (den_bound A)
  rw [pow_add]
  exact Nat.mul_le_mul (by decide) (Nat.lt_two_pow_self.le)

#print axioms rounded
#print axioms gamma
#print axioms den_bound
#print axioms star_bound

end
end SignedWalk.Circle.Radix.Size
