/-
Specialization to the actual encoder. One denominator works for every bar.
-/
import BitRotation
import SizeData

namespace SignedWalk.Circle.Radix.Size
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

open Finset
variable {V C W : Type} (A : Code V C W)

/-- Given an admissible rounded offset, no extra positivity hypothesis is needed. -/
lemma star_positive {p : ℕ} (hq : A.Admissible ((p:ℝ)/(Dstar A:ℝ))) :
    0 < Dstar A := by
  by_contra! h
  have he := Nat.eq_zero_of_le_zero h
  have hx := hq.left
  rw [he,Nat.cast_zero,div_zero] at hx
  nlinarith [Real.sqrt_nonneg 2,Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]

lemma column_eight (I : Input) (i : ℕ) (hi : i < I.m) :
    ∀ n ∈ I.rows.map (valAt i), n.natAbs ≤ 8 := by
  intro n hn
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hn
  have h : |r i| ≤ ∑ j ∈ range I.m, |r j| :=
    single_le_sum (f:=fun j => |r j|) (fun j _ => abs_nonneg _) (mem_range.mpr hi)
  have he : |r i| ≤ 8 := h.trans (I.weights _ hr)
  rw [← Int.natCast_natAbs] at he
  unfold valAt
  exact_mod_cast he

def E (p : ℕ) := common (1000000*(A.m+1)) (Dstar A) p (Jn A)

theorem encoded_root (p : ℕ) (hq : A.Admissible ((p:ℝ)/(Dstar A:ℝ)))
    (i : ℕ) (hi : i < A.m) :
    Root (E A p) ((A.book _ hq).rotations i) := by
  have h := common_root p (D:=1000000*(A.m+1)) (star_positive A hq)
    (by positivity) (column_eight (A.book _ hq) i hi)
  rw [List.length_map] at h
  change Root (E A p) (step A.s ((A.book _ hq).rows.map (valAt i))
    (J * offset ((p:ℝ)/Dstar A)))
  rw [IntegerBars.initial,show A.s = 1/((1000000*(A.m+1):ℕ):ℝ) from by simp [Code.s]]
  exact h

theorem E_bound (p : ℕ) (hp : p ≤ Dstar A) :
    E A p ≤ 2^((61 + 4*A.m + 14*Jn A)*(1 + 8*Jn A)) := by
  have hd : den A ≤ 2^(30+2*A.m+7*Jn A) :=
    (den_bound A).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have h := common_bits (D:=1000000*(A.m+1)) (n:=Jn A) hp (star_bound A) hd
  rw [show 1+2*(30+2*A.m+7*Jn A) = 61+4*A.m+14*Jn A by omega] at h
  exact h

theorem chord_bits (p : ℕ) (hp : p ≤ Dstar A)
    (hq : A.Admissible ((p:ℝ)/(Dstar A:ℝ))) :
    ∃ B : ℕ, 0 < B ∧ B ≤ 2^((61 + 4*A.m + 14*Jn A)*(1 + 8*Jn A)) ∧
      ∀ i < A.m, IntegerBars.Integral ((B:ℝ)* Bars.chord ((A.book _ hq).rotations i)) :=
  ⟨E A p, common_pos _ _ _ _ (star_positive A hq), E_bound A p hp,
    fun i hi => (encoded_root A p hq i hi).chord⟩

theorem encoded_coordinates (p : ℕ) (hq : A.Admissible ((p:ℝ)/(Dstar A:ℝ)))
    (i : ℕ) (hi : i < A.m) :
    Coords (E A p ^ 2) ((A.book _ hq).rotations i) := by
  obtain ⟨x,hx,h⟩ := encoded_root A p hq i hi
  rw [h,pow_two]
  exact hx.mul hx

#print axioms encoded_root
#print axioms E_bound
#print axioms chord_bits
#print axioms encoded_coordinates
end
end SignedWalk.Circle.Radix.Size

