/-
Sharper bounds in terms of any binary length L of the number of columns.
The signed coordinate numerators have the same modulus bound as the denominator.
-/
import BitRotWalk

namespace SignedWalk.Circle.Radix.Size
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {V C W : Type} (A : Code V C W)
variable {L : ℕ}

lemma den_bits (hm : A.m < 2^L) : den A ≤ 2^(20+L+7*Jn A) := by
  rw [den,pow_add,pow_add,pow_mul]
  exact Nat.mul_le_mul (Nat.mul_le_mul (by decide) hm) (by norm_num)

lemma star_bits (hm : A.m < 2^L) : Dstar A ≤ 2^(30+2*L+7*Jn A) := by
  rw [show 30+2*L+7*Jn A = (10+L)+(20+L+7*Jn A) by omega,pow_add]
  refine Nat.mul_le_mul ?_ (den_bits A hm)
  rw [pow_add]
  exact Nat.mul_le_mul (by decide) hm.le

def rowBudget (L : ℕ) := (61+4*L+14*Jn A)*(1+8*Jn A)

theorem E_bits (hm : A.m < 2^L) (p : ℕ) (hp : p ≤ Dstar A) :
    E A p ≤ 2^(rowBudget A L) := by
  have hd : den A ≤ 2^(30+2*L+7*Jn A) :=
    (den_bits A hm).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have h := common_bits (D:=1000000*(A.m+1)) (n:=Jn A) hp (star_bits A hm) hd
  rw [show 1+2*(30+2*L+7*Jn A) = 61+4*L+14*Jn A by omega] at h
  exact h

/-- Simultaneous integer witnesses for each half-angle and chord. -/
theorem bar_heights (hm : A.m < 2^L) (p : ℕ) (hp : p ≤ Dstar A)
    (hq : A.Admissible ((p:ℝ)/(Dstar A:ℝ))) :
    0 < E A p ∧ E A p ≤ 2^(rowBudget A L) ∧
    ∀ i < A.m, ∃ z : State, ∃ x y : ℤ,
      (A.book _ hq).rotations i = z*z ∧
      (E A p : ℝ)*z.val.1 = x ∧ (E A p : ℝ)*z.val.2 = y ∧
      x^2+y^2 = (E A p : ℤ)^2 ∧
      (E A p : ℝ)*Bars.chord ((A.book _ hq).rotations i) = ((2*|y| : ℤ):ℝ) ∧
      |x| ≤ 2^(rowBudget A L) ∧ |y| ≤ 2^(rowBudget A L) ∧
      2*|y| ≤ 2^(rowBudget A L + 1) := by
  have hb := E_bits A hm p hp
  have hi : (E A p : ℤ) ≤ 2^(rowBudget A L) := by exact_mod_cast hb
  refine ⟨common_pos _ _ _ _ (star_positive A hq),hb,?_⟩
  intro i h
  obtain ⟨z,hz,he⟩ := encoded_root A p hq i h
  obtain ⟨x,y,hx,hy,hxy,xb,yb⟩ := hz.height
  refine ⟨z,x,y,he,hx,hy,hxy,?_,xb.trans hi,yb.trans hi,?_⟩
  · rw [he]
    change (E A p : ℝ)*Bars.chord (act z z) = _
    rw [Bars.half_chord]
    push_cast
    rw [← hy,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (E A p))]
    ring
  · rw [pow_succ']
    exact mul_le_mul_of_nonneg_left (yb.trans hi) (by decide)


theorem prefix_heights (p : ℕ) (hp : p ≤ Dstar A)
    (hq : A.Admissible ((p:ℝ)/(Dstar A:ℝ))) :
    0 < pathDen A p ^ 2 ∧
    pathDen A p ^ 2 ≤ 2^((61 + 4*A.m + 14*Jn A)*(A.m + 8*Jn A)*2) ∧
    ∀ x : Word, ∀ n ≤ A.m, ∃ u v : ℤ,
      ((pathDen A p ^ 2 : ℕ):ℝ) * (walk (A.book _ hq).model x n).val.1 = u ∧
      ((pathDen A p ^ 2 : ℕ):ℝ) * (walk (A.book _ hq).model x n).val.2 = v ∧
      u^2+v^2 = ((pathDen A p ^ 2 : ℕ):ℤ)^2 ∧
      |u| ≤ ((pathDen A p ^ 2 : ℕ):ℤ) ∧ |v| ≤ ((pathDen A p ^ 2 : ℕ):ℤ) := by
  have ht := star_positive A hq
  have h : 0 < pathDen A p := by
    unfold pathDen factors
    refine Nat.mul_pos (by positivity) ?_
    exact Finset.prod_pos fun i _ => by positivity
  refine ⟨by positivity,?_,fun x n hn => (prefix_coordinates A p hq x hn).height⟩
  rw [pow_mul]
  exact Nat.pow_le_pow_left (path_bound A p hp) 2
#print axioms prefix_heights

#print axioms den_bits
#print axioms star_bits
#print axioms E_bits
#print axioms bar_heights
end
end SignedWalk.Circle.Radix.Size

