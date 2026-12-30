import Valuation
import AdverseNoise
import Equal
namespace SignedWalk.Circle.Radix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Edge
open Measure Codes.Graph IntegerBars
variable {U : Type} [Fintype U] {n m : ℕ} (G : Inc U n) {o : ℕ → Col U n} (perm : Codes.Ordered m o)

def measured {q : ℝ} (h : (enc G perm).Admissible q) (Q : ℕ) (T : ℤ) (k : ℕ) : Prop :=
  let I := (enc G perm).book q h
  ∀ (μ : Shape → ℝ), Laws Q k (Hull.actual pole k) μ →
  ∀ (p : ℕ → Plane) (A B C D' : Plane),
  Bars.Framework Q I.rotations m p A B C D' →
    let W := body Q k m p A B C D'
    ∃ x u v w z, Bars.coded Q I.rotations m p A B C D' x u v w z ∧
      ((T:ℝ) < μ W ↔
       Input.ok A B C D' ∧ ∃ e b, matchesFibre G perm x e b ∧
         μ W = (Q:ℝ)^(k+2) * (mult k * score G perm q e) ∧
         ∀ i j, i < j → j ≤ m → (p i = p j ↔ Codes.restrict o i j = D G e))

theorem all_orders (g : Simple G) (k : ℕ) :
    let M := Fintype.card (Col U n)
    ∃ (q : ℚ) (Q : ℕ) (T : ℤ)
        (ha : ∀ (o : ℕ → Col U n) (ho : Codes.Ordered M o), (enc G ho).Admissible q),
      0 < Q ∧ 0 < T ∧
      (∀ (o : ℕ → Col U n) (ho : Codes.Ordered M o),
        let I := (enc G ho).book q (ha o ho)
        Rescaled I k Q ∧ (Q:ℝ)^(k+2)*threshold I k = T ∧
        measured G ho (ha o ho) Q T k ∧
        (∀ e f, score G ho q e = score G ho q f ↔ e = f) ∧
        (∀ e, ∃ f : Fintype (Fibre G ho (ha o ho) e), @Fintype.card _ f = 16)) ∧
      ∀ S : E n → Prop, LinearForest G S ↔
      ∃ (o : ℕ → Col U n) (ho : Codes.Ordered M o), edges G ho (ha o ho) S := by
  obtain ⟨q,Q,T,ha,hQ,hT,allH,active⟩ := classification G g k
  refine ⟨q,Q,T,ha,hQ,hT,?_,active⟩
  intro o ho
  obtain ⟨scale,ht⟩ := allH o ho
  refine ⟨scale,ht,?_,scores G ho (ha o ho),cardinal G ho (ha o ho)⟩
  intro μ laws p A B C D' hf
  dsimp only
  rw [← ht]
  exact volume_test G ho (ha o ho) (Nat.cast_pos.mpr hQ) k μ laws p A B C D' hf

#print axioms all_orders
end Edge

end
end SignedWalk.Circle.Radix
