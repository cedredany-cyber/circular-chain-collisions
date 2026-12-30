import BitRotHeight
import SizeScale

namespace SignedWalk.Circle.Radix.Size
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
open IntegerBars
variable {V C W : Type} (A : Code V C W)


def bits (b c : ℕ) := c + rowBudget A b + (20+b+7*Jn A)*2

theorem heightQ {b p : ℕ} (hm : A.m < 2^b) (hp : p ≤ Dstar A) (c : ℕ) :
    Q A c (E A p) ≤ 2^bits A b c := by
  rw [Q,bits,pow_add,pow_add,pow_mul]
  exact Nat.mul_le_mul (Nat.mul_le_mul Nat.lt_two_pow_self.le (E_bits A hm p hp))
    (Nat.pow_le_pow_left (den_bits A hm) _)

/-- The sharper size estimate for a single explicit scale and any valid
binary width of m, with the same integers for all permutations. -/
theorem binary_data (k : ℕ) :
    ∃ c t : ℕ, ∀ {V C W : Type} (A : Code V C W), 0 < A.m →
    ∃ (p : ℕ) (hq : A.Admissible ((p:ℝ)/(Dstar A:ℝ))),
      p ≤ Dstar A ∧
      ∀ b : ℕ, A.m < 2^b →
      let u := Q A c (E A p)
      u ≤ 2^bits A b c ∧
      ∀ (o : ℕ → Codes.Label V C) (h : Codes.Ordered A.m o),
      let I := (reorder A o h).book _ (reorder_admissible A o h hq)
      Rescaled I k u ∧ FitsAll I k u (bits A b c) t := by
  obtain ⟨c,hc,hC⟩ := clear_list _ (fixedRat k)
  obtain ⟨t,ht⟩ := stockBound (stock k)
  refine ⟨c,t,?_⟩
  intro V C W A hm
  obtain ⟨p,hp,hq⟩ := rounded A hm
  refine ⟨p,hq,hp,fun b hb => ⟨heightQ A hb hp c,fun o h => ?_⟩⟩
  have he : 0 < E A p := common_pos _ _ _ _ (star_positive A hq)
  have hr := rescale A k c (E A p) hc he hC hq (fun i hi => (encoded_root A p hq i hi).chord)
  have all := reorder_rescaled A o h hq hr
  exact ⟨all,fits_all _ all (heightQ A hb hp c) ht⟩

#print axioms heightQ
#print axioms binary_data

end
end SignedWalk.Circle.Radix.Size
