/-
Normalize a physical framework and relate its scaled integer threshold to
the encoded-winner predicate. The spatial constructor uses k+1 transverse
coordinates, hence ambient dimension k+3 and multiplier index k+1.
-/
import IntegerBars

namespace SignedWalk.Circle.Radix.IntegerBars
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000

def normalize (Q : ℝ) (p : Plane) : Plane := (p.1/Q,p.2/Q)
def projection (Q : ℝ) (p : ℕ → Plane) := fun i => normalize Q (p i)

theorem normalize_iff {Q : ℝ} (hQ : 0 < Q) (p q : Plane) :
    normalize Q p = q ↔ p = Bars.scale Q q := by
  simp only [normalize,Bars.scale,Prod.ext_iff,div_eq_iff hQ.ne',mul_comm Q]

theorem unscale {Q : ℝ} (hQ : 0 < Q) (p : Plane) :
    Bars.scale Q (normalize Q p) = p := ((normalize_iff hQ p _).mp rfl).symm

theorem normalize_inj {Q : ℝ} (hQ : 0 < Q) (p q : Plane) :
    normalize Q p = normalize Q q ↔ p=q := by rw [normalize_iff hQ,unscale hQ]

theorem normalize_embed {Q : ℝ} (hQ : 0 < Q) (p : Plane) (R : ℝ) (t : State) :
    p = Bars.embed (Q*R) t ↔ normalize Q p = Bars.embed (1*R) t := by
  rw [normalize_iff hQ]
  simp [Bars.embed,Bars.scale,mul_assoc]

theorem normalize_code {Q : ℝ} (hQ : 0 < Q) (rot : ℕ → State) (m : ℕ)
    (p : ℕ → Plane) (A B C D : Plane) (s : Word) (u v w z : Bool) :
    Bars.coded Q rot m p A B C D s u v w z ↔
      Bars.coded 1 rot m (projection Q p) (normalize Q A) (normalize Q B)
        (normalize Q C) (normalize Q D) s u v w z := by
  unfold Bars.coded
  simp only [normalize_embed hQ,projection]

theorem normalize_frame {Q : ℝ} (hQ : 0 < Q) (rot : ℕ → State) (m : ℕ)
    (p : ℕ → Plane) (A B C D : Plane) :
    Bars.Framework Q rot m p A B C D ↔
      Bars.Framework 1 rot m (projection Q p) (normalize Q A) (normalize Q B)
        (normalize Q C) (normalize Q D) := by
  rw [Bars.framework_iff hQ,Bars.framework_iff (by norm_num)]
  simp only [normalize_code hQ]

/-- Here n is the transverse dimension, with n=0 in the planar case.
The planar section has been normalized by Q before evaluating Input.area. -/
def scaledArea (Q : ℝ) (n m : ℕ) (p : ℕ → Plane) (A B C D : Plane) :=
  Hull.factor n (Hull.scaledPoles ω n (Q*252)) *
  (Q^2 * Input.area (projection Q p) m (normalize Q A) (normalize Q B)
      (normalize Q C) (normalize Q D))

variable {V C W : Type} (A : Code V C W)
def Winners (q : ℝ) (hq : A.Admissible q) (Q : ℝ)
    (p : ℕ → Plane) (U B D E : Plane) : Prop :=
  ∃ x u v w z b, Bars.coded Q (A.book q hq).rotations A.m p U B D E x u v w z ∧
      Input.ok (normalize Q U) (normalize Q B) (normalize Q D) (normalize Q E) ∧
      Codes.Model A.φ b ∧
      (A.agrees x (Codes.pack A.φ b) ∨ A.agrees x (fun a => -Codes.pack A.φ b a))

theorem integer_winners {q : ℝ} (hq : A.Admissible q) (odd : ∃ k, A.m=2*k+1)
    {Q : ℕ} (hQ : 0 < Q) (n : ℕ) {T : ℤ}
    (ht : (Q:ℝ)^(n+2)*threshold (A.book q hq) n = T)
    (p : ℕ → Plane) (U B D E : Plane) :
    (Bars.Framework Q (A.book q hq).rotations A.m p U B D E ∧
        T < scaledArea Q n A.m p U B D E) ↔ Winners A q hq Q p U B D E := by
  have hp : (0:ℝ) < Q := Nat.cast_pos.mpr hQ
  rw [normalize_frame hp,scaledArea,← ht,scaled_test n hp]
  exact ((A.encoded_winner hq _ _ _ _ _ odd).trans (by
    simp only [Winners,normalize_code hp]))

theorem integer_spatial {q : ℝ} (hq : A.Admissible q) (odd : ∃ k, A.m=2*k+1)
    {Q : ℕ} (hQ : 0 < Q) (k : ℕ) {T : ℤ}
    (ht : (Q:ℝ)^(k+3)*threshold (A.book q hq) (k+1) = T)
    (p : ℕ → Bars.Vertex) (U B D E : Bars.Vertex) :
    (Bars.Spatial ω k Q (A.book q hq).rotations A.m p U B D E ∧
        T < scaledArea Q (k+1) A.m (fun i => (p i).1) U.1 B.1 D.1 E.1) ↔
      Bars.AllFlat k A.m p U B D E ∧
        Winners A q hq Q (fun i => (p i).1) U.1 B.1 D.1 E.1 := by
  rw [Bars.spatial_iff ω omega_signs.2.ne' k (Nat.cast_pos.mpr hQ),and_assoc,
      integer_winners A hq odd hQ (k+1) ht]

/-- Every permutation uses the same fixed q, Q and T. All lengths are
positive integers by Rescaled.positive. -/
theorem all_orders_spatial (k : ℕ) (odd : ∃ j, A.m=2*j+1) :
    ∃ (q : ℚ) (hq : A.Admissible q) (Q : ℕ) (T : ℤ), 0 < Q ∧ 0 < T ∧
      ∀ (o : ℕ → Codes.Label V C) (h : Codes.Ordered A.m o),
        let A' := reorder A o h
        let hq' := reorder_admissible A o h hq
        let I := A'.book q hq'
        Rescaled I (k+1) Q ∧
          ∀ (p : ℕ → Bars.Vertex) (U B D E : Bars.Vertex),
          (Bars.Spatial ω k Q I.rotations A.m p U B D E ∧
            T < scaledArea Q (k+1) A.m (fun i => (p i).1) U.1 B.1 D.1 E.1) ↔
            Bars.AllFlat k A.m p U B D E ∧
              Winners A' q hq' Q (fun i => (p i).1) U.1 B.1 D.1 E.1 := by
  obtain ⟨q,hq,Q,T,hQ,hT,all⟩ := common_scale A (k+1)
  exact ⟨q,hq,Q,T,hQ,hT,fun o h => ⟨(all o h).1,
    integer_spatial (reorder A o h) (reorder_admissible A o h hq)
      odd hQ k (all o h).2⟩⟩

theorem all_orders_plane (odd : ∃ j, A.m=2*j+1) :
    ∃ (q : ℚ) (hq : A.Admissible q) (Q : ℕ) (T : ℤ), 0 < Q ∧ 0 < T ∧
      ∀ (o : ℕ → Codes.Label V C) (h : Codes.Ordered A.m o),
        let A' := reorder A o h
        let hq' := reorder_admissible A o h hq
        let I := A'.book q hq'
        Rescaled I 0 Q ∧
          ∀ (p : ℕ → Plane) (U B D E : Plane),
          (Bars.Framework Q I.rotations A.m p U B D E ∧
            T < scaledArea Q 0 A.m p U B D E) ↔
            Winners A' q hq' Q p U B D E := by
  obtain ⟨q,hq,Q,T,hQ,hT,all⟩ := common_scale A 0
  exact ⟨q,hq,Q,T,hQ,hT,fun o h => ⟨(all o h).1,
    integer_winners (reorder A o h) (reorder_admissible A o h hq)
      odd hQ 0 (all o h).2⟩⟩

#print axioms normalize_inj
#print axioms normalize_frame
#print axioms integer_winners
#print axioms integer_spatial
#print axioms all_orders_spatial
#print axioms all_orders_plane

end
end SignedWalk.Circle.Radix.IntegerBars
