import Certificate
import RigidVolume
import PhysicalCollision
namespace SignedWalk.Circle.Radix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Physical
open Codes.Graph
variable {U : Type} [Fintype U] {n m k : ℕ} (G : Inc U n) {o : ℕ → Col U n} (perm : Codes.Ordered m o)
variable {q : ℝ} (h : (Edge.enc G perm).Admissible q) {Q : ℝ}


open IntegerBars

theorem same_score {p : ℕ → Col U n} (hp : Codes.Ordered m p) (e : E n) :
    Edge.score G perm q e = Edge.score G hp q e := by
  unfold Edge.score Edge.heightKey Code.outputState Code.core
  rw [after_map,after_map]
  rfl

theorem full_test (pos : 0 < Q) (e : E n) (R : Raw k m) (hr : Direct.Valid Q pole R)
    (b : Band G perm h Q e R) (j : Bool) : Collision R ↔ Hit G o m e j := by
  obtain ⟨P,hp⟩ := to_pinned R hr
  have l := (band_pinned G perm h pos e P).mp (band_inv G perm h Q e hp b)
  exact (collision_congr hp).trans
    (selected_collision G perm h pos e P ((level_iff G perm h pos e P).mp l) j)

def fullPattern (k : ℕ) (Q : ℝ) (S : E n → Prop) :=
  ∀ e (R : Raw k m), Direct.Valid Q pole R → Band G perm h Q e R → (Collision R ↔ S e)

theorem full_iff (pos : 0 < Q) (k : ℕ) (S : E n → Prop) :
    fullPattern G perm h k Q S ↔ Edge.edges G perm h S := by
  rw [Edge.realized G perm h S]
  constructor
  · intro a e j
    let P := sixteen G perm h k pos e (false,false,false,false)
    have b := (band_pinned G perm h pos e P.val).mpr P.property
    have v := Direct.fixed_valid Q pole (read P.val)
    exact (full_test G perm h pos e _ v b j).symm.trans (a e _ v b)
  · intro a e R hv b
    exact (full_test G perm h pos e R hv b false).trans (a e false)

/-- Uniform integer scale and threshold. The entire high-volume locus of the
actual unpinned bar equations decomposes into invariant levels of sixteen
direct congruence classes each. The finite graph controls all orders. -/
theorem classification (g : Simple G) (k : ℕ) :
    let M := Fintype.card (Col U n)
    ∃ (q : ℚ) (Q : ℕ) (T : ℤ)
        (ha : ∀ (o : ℕ → Col U n) (ho : Codes.Ordered M o), (Edge.enc G ho).Admissible q),
      0 < Q ∧ 0 < T ∧
      (∀ (o : ℕ → Col U n) (ho : Codes.Ordered M o),
        let I := (Edge.enc G ho).book q (ha o ho)
        let W := fun e => stretch Q k (Edge.score G ho q e)
        Rescaled I k Q ∧ stretch Q k (Hull.T2 I.γ) = T ∧
        Function.Injective W ∧
        (∀ (p : ℕ → Col U n) (hp : Codes.Ordered M p) e,
          W e = stretch Q k (Edge.score G hp q e)) ∧
        (∀ (R : Raw k M), Direct.Valid Q pole R → Along R Q I.rotations →
          ((T:ℝ) < rawVol R ↔ ∃ e, Band G ho (ha o ho) Q e R)) ∧
        (∀ e, ∃ f : Fintype (Orbits G ho (ha o ho) k Q e), @Fintype.card _ f = 16)) ∧
      ∀ S : E n → Prop, LinearForest G S ↔
      ∃ (o : ℕ → Col U n) (ho : Codes.Ordered M o), fullPattern G ho (ha o ho) k Q S := by
  obtain ⟨q,Q,T,ha,hQ,hT,allH,active⟩ := Edge.classification G g k
  have pos : (0:ℝ) < Q := Nat.cast_pos.mpr hQ
  refine ⟨q,Q,T,ha,hQ,hT,?_,fun S => ?_⟩
  · intro o ho
    let I := (Edge.enc G ho).book q (ha o ho)
    have ht : stretch Q k (Hull.T2 I.γ) = T := (allH o ho).2
    refine ⟨(allH o ho).1,ht,?_,?_,?_,count_orbits G ho (ha o ho) k pos⟩
    · intro e f eq
      exact (Edge.scores G ho (ha o ho) e f).mp ((stretch_inj pos k).mp eq)
    · intro p hp e
      exact congrArg (stretch Q k) (same_score G ho hp e)
    · intro R hv hb
      rw [← all_bands G ho (ha o ho) pos R hv,← ht]
      exact ⟨fun l => ⟨hb,l⟩,fun a => a.2⟩
  · rw [active S]
    exact exists_congr fun o => exists_congr fun ho => (full_iff G ho (ha o ho) pos k S).symm

#print axioms same_score
#print axioms full_test
#print axioms full_iff
#print axioms classification

end Physical

end
end SignedWalk.Circle.Radix
