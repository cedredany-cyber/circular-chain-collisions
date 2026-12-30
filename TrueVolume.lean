import Volume
namespace SignedWalk.Circle.Radix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Physical
open Codes.Graph
variable {U : Type} [Fintype U] {n m k : ℕ} (G : Inc U n) {o : ℕ → Col U n} (perm : Codes.Ordered m o)
variable {q : ℝ} (h : (Edge.enc G perm).Admissible q) {Q : ℝ}


def stretch (Q : ℝ) (k : ℕ) (s : ℝ) := Q^(k+2)*(mult k*s)

theorem stretch_inj (pos : 0 < Q) (k : ℕ) {x y : ℝ} :
    stretch Q k x = stretch Q k y ↔ x=y := by
  exact ⟨fun h => mul_left_cancel₀ (mult_pos k).ne' (mul_left_cancel₀ (pow_pos pos (k+2)).ne' h),congrArg (stretch Q k)⟩

def high (Q : ℝ) (P : Pose k m) :=
  let I := (Edge.enc G perm).book q h
  Frame Q I.rotations P ∧ stretch Q k (Hull.T2 I.γ) < euclidean Q P

def level (Q : ℝ) (e : E n) (P : Pose k m) :=
  high G perm h Q P ∧ euclidean Q P = stretch Q k (Edge.score G perm q e)

theorem level_iff (pos : 0 < Q) (e : E n) (P : Pose k m) :
    level G perm h Q e P ↔ Selected G perm h Q e P := by
  let I := (Edge.enc G perm).book q h
  constructor
  · rintro ⟨⟨fr,hv⟩,eq⟩
    have t := compare I pos (Edge.enc G perm).odd P fr
    exact ⟨fr,t.1.mp hv,(stretch_inj pos k).mp ((t.2 hv).symm.trans eq)⟩
  · rintro ⟨fr,ha,eq⟩
    have t := compare I pos (Edge.enc G perm).odd P fr
    have hv := t.1.mpr ha
    exact ⟨⟨fr,hv⟩,(t.2 hv).trans (congrArg (stretch Q k) eq)⟩

def sixteen (k : ℕ) (pos : 0 < Q) (e : E n) :
    Edge.Tag ≃ {P : Pose k m // level G perm h Q e P} :=
  transport G perm h pos e _ (level_iff G perm h pos e)

theorem actual_count (k : ℕ) (pos : 0 < Q) (e : E n) :
    ∃ f : Fintype {P : Pose k m // level G perm h Q e P}, @Fintype.card _ f = 16 := by
  let t := sixteen G perm h k pos e
  let f := Fintype.ofEquiv _ t
  exact ⟨f,(Fintype.card_congr t.symm).trans Edge.sixteen⟩

theorem levels (pos : 0 < Q) (P : Pose k m) :
    high G perm h Q P ↔ ∃ e, level G perm h Q e P := by
  constructor
  · rintro ⟨fr,big⟩
    let I := (Edge.enc G perm).book q h
    obtain ⟨flat,bar⟩ := (frame_iff pos _ P).mp fr
    have hi := (compare I pos (Edge.enc G perm).odd P fr).1.mp big
    obtain ⟨e,_,label⟩ := (Edge.picked G perm h _).mp ⟨bar,hi⟩
    exact ⟨e,(level_iff G perm h pos e P).mpr ⟨fr,hi,Edge.level G perm h label⟩⟩
  · rintro ⟨e,a,_⟩;exact a

def clash (P : Pose k m) := ∃ i j, i < j ∧ j ≤ m ∧ P.atN i = P.atN j

theorem clash_iff (pos : 0 < Q) (P : Pose k m) (hf : Flat P) :
    clash P ↔ Edge.collision (project Q P) := by
  have cmp (i j : ℕ) (l : i < j) (r : j ≤ m) :
      P.atN i = P.atN j ↔ (project Q P).p i = (project Q P).p j := by
    rw [project_p,IntegerBars.projection,IntegerBars.projection,IntegerBars.normalize_inj pos]
    change _ ↔ (P.atN i).1 = (P.atN j).1
    have hz (t : ℕ) (ht : t ≤ m) : (P.atN t).2 = 0 := by
      rw [Pose.atN,dite_eq_left ht];apply hf.1
    exact ⟨congrArg Prod.fst, fun a => Prod.ext a ((hz i (by omega)).trans (hz j r).symm)⟩
  exact ⟨fun ⟨i,j,l,r,e⟩ => ⟨i,j,l,r,(cmp i j l r).mp e⟩,
    fun ⟨i,j,l,r,e⟩ => ⟨i,j,l,r,(cmp i j l r).mpr e⟩⟩

def pattern (Q : ℝ) (k : ℕ) (S : E n → Prop) :=
  ∀ e (P : Pose k m), level G perm h Q e P → (clash P ↔ S e)

theorem pattern_iff (pos : 0 < Q) (k : ℕ) (S : E n → Prop) :
    pattern G perm h Q k S ↔ Edge.edges G perm h S := by
  constructor
  · intro l e P hp hv
    have a : level G perm h Q e (lift k Q P) := by
      rw [level_iff G perm h pos,selected_iff G perm h pos,project_lift pos]
      exact ⟨flat_lift k Q P,hp,hv⟩
    have b := (clash_iff pos _ (flat_lift k Q P)).symm.trans (l e _ a)
    rwa [project_lift pos] at b
  · intro l e P a
    rw [level_iff G perm h pos,selected_iff G perm h pos] at a
    exact (clash_iff pos P a.1).trans (l e _ a.2.1 a.2.2)

#print axioms levels
#print axioms actual_count
#print axioms pattern_iff

end Physical

end
end SignedWalk.Circle.Radix
