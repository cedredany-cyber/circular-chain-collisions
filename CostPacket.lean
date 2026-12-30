import CostTotal
import SerialPolynomial
namespace SignedWalk.Circle.Radix.Size.Work
set_option autoImplicit false
set_option maxHeartbeats 2600000

open scoped Classical
open IntegerBars
noncomputable section
variable {V C W : Type} (A : Code V C W) {k c H : ℕ} (b : Bank k c H)

/-- Use only integer results in the packet, without reading any real floor.
The finite order of records is a layout convention. -/
def packet : Serial.Packet :=
  ⟨k+2,k+A.m+6,A.m,(scaleOp c (den A) (ec A)).val.toNat,(outputT A b).val.toNat,
    List.ofFn fun i : Fin (Serial.count k A.m) =>
      let e := Serial.enum k A.m i
      let p := Serial.endpoints k A.m e
      ⟨p.1.val,p.2.val,(writeBar A b e).val.toNat⟩⟩

lemma natval {x : ℝ} {a : ℤ} (h : (a:ℝ) = x) (h0 : 0 < x) : a.toNat = ⌊x⌋₊ := by
  subst x
  have ha := Int.cast_pos.mp h0
  have he : (a.toNat:ℝ) = (a:ℝ) := by exact_mod_cast Int.toNat_of_nonneg ha.le
  rw [←he,Nat.floor_natCast]

lemma valid (hm : 0 < A.m) (b : Bank k c H) :
    Rescaled (instanceOf A hm) k (unitQ A c) := by
  have h := (admissible A hm).2
  have he : 0 < ec A := common_pos _ _ _ _ (star_positive A h)
  exact rescale A k c (ec A) b.pos he (fun x hx => ⟨_,b.exact x hx⟩) h
    (fun i hi => (encoded_root A _ h i hi).chord)

theorem packet_eq (hm : 0 < A.m) :
    packet A b = Serial.graph (instanceOf A hm) k (unitQ A c) := by
  have ht := valid A hm b
  obtain ⟨_,t,w⟩ := generate A b hm
  have he (e : DTree.Bar k A.m) :
      (writeBar A b e).val.toNat =
      ⌊DTree.length (unitQ A c) (instanceOf A hm).rotations e⌋₊ :=
    natval (w e).2 (DTree.length_positive ht e).2
  unfold packet Serial.graph Serial.packet Serial.table
  rw [scale_value,Int.toNat_natCast,natval t.2 ht.positive.2.2.2.2]
  congr 1
  apply congrArg List.ofFn
  funext i
  simp only [Serial.item,Serial.weights,he]
  rfl

/-- Width counts magnitude bits. Sign is charged separately. -/
theorem safeguards (hm : 0 < A.m) :
    let w := words A k c H
    (∀ z ∈ (pivots (Dstar A) (rounds A)).2, z*z < 2^w) ∧
    2*Dstar A*Dstar A < 2^w ∧
    (∀ i < A.m, ProdCost.Safe (ProdCost.run A (chosen A) i).trace (2^w-1)) ∧
    (∀ x ∈ (scaleOp c (den A) (ec A)).trace, |x| < 2^w) ∧
    (∀ x ∈ (outputT A b).trace, |x| < 2^w) ∧
    ∀ e : DTree.Bar k A.m, ∀ x ∈ (writeBar A b e).trace, |x| < 2^w := by
  obtain ⟨_,_,he,_,_,hp⟩ := inputs A hm c H
  have h : pre A c H < words A k c H := by
    have := Nat.le_mul_of_pos_right (pre A c H+1) (show 0 < cap k by unfold cap;omega)
    unfold words;omega
  have e : 2*ec A < 2^words A k c H := lt_of_le_of_lt he (Nat.pow_lt_pow_right (by decide) h)
  have f : (2:ℕ)^(2*rounds A) ≤ 2^words A k c H :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have l : (2:ℤ)^((pre A c H+1)*cap k) < 2^words A k c H :=
    pow_lt_pow_right₀ (by decide) (by unfold words;omega)
  obtain ⟨_,_,_,_,u,v,_⟩ := setup A
  obtain ⟨s,t,a⟩ := generate A b hm
  refine ⟨fun z hz => (u z hz).trans_le f,v.trans_le f,?_,fun z hz => (s.1.2 z hz).trans_lt l,
    fun z hz => (t.1.2 z hz).trans_lt l,fun edge z hz => ((a edge).1.2 z hz).trans_lt l⟩
  intro i hi
  exact (ProdCost.column_cost A _ (admissible A hm).2 i hi).2.1.inc
    (show 2*ec A ≤ 2^words A k c H - 1 by omega)
#print axioms valid
#print axioms packet_eq
#print axioms safeguards
end

end SignedWalk.Circle.Radix.Size.Work

