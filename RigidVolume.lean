import TrueVolume
import Invariant
import PhysicalDirect
namespace SignedWalk.Circle.Radix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Physical
open Codes.Graph
variable {U : Type} [Fintype U] {n m k : ℕ} (G : Inc U n) {o : ℕ → Col U n} (perm : Codes.Ordered m o)
variable {q : ℝ} (h : (Edge.enc G perm).Admissible q) {Q : ℝ}


def rawVol (R : Raw k m) := SignedWalk.Euclid.vol (convexHull ℝ (verts R))

lemma rawVol_pinned (Q : ℝ) (P : Pose k m) :
    rawVol (pinned Q P) = euclidean Q P := by
  rw [rawVol,verts_pinned]; rfl

theorem rawVol_related {R S : Raw k m} (hr : Direct.Related R S) :
    rawVol R = rawVol S := by
  obtain ⟨f,hf,ha,hp⟩ := hr
  unfold rawVol verts
  rw [← rawPoints_map ha hp,Direct.volume_image _ hf]

def Above (Q : ℝ) (R : Raw k m) :=
  let I := (Edge.enc G perm).book q h
  Along R Q I.rotations ∧ stretch Q k (Hull.T2 I.γ) < rawVol R

def Band (Q : ℝ) (e : E n) (R : Raw k m) :=
  Above G perm h Q R ∧ rawVol R = stretch Q k (Edge.score G perm q e)

theorem above_inv (Q : ℝ) : Direct.Invariant (Above G perm h (k:=k) Q) := by
  intro R S hr hp
  exact ⟨along_invariant Q _ hr hp.1,by rw [← rawVol_related hr];exact hp.2⟩

theorem band_inv (Q : ℝ) (e : E n) : Direct.Invariant (Band G perm h (k:=k) Q e) := by
  intro R S hr hp
  exact ⟨above_inv G perm h Q hr hp.1,(rawVol_related hr).symm.trans hp.2⟩

lemma above_pinned (pos : 0 < Q) (P : Pose k m) :
    Above G perm h Q (pinned Q P) ↔ high G perm h Q P := by
  simp only [Above,high,along_iff pos,rawVol_pinned]

lemma band_pinned (pos : 0 < Q) (e : E n) (P : Pose k m) :
    Band G perm h Q e (pinned Q P) ↔ level G perm h Q e P := by
  rw [Band,above_pinned G perm h pos,rawVol_pinned];rfl

abbrev Orbits (k : ℕ) (Q : ℝ) (e : E n) :=
  Direct.classes Q pole (Band G perm h (k:=k) Q e)

def orbitTags (k : ℕ) (pos : 0 < Q) (e : E n) :
    Edge.Tag ≃ Orbits G perm h k Q e :=
  ((sixteen G perm h k pos e).trans
    (Equiv.subtypeEquivRight (fun P => (band_pinned G perm h pos e P).symm))).trans
      (classesEquiv pos _ (band_inv G perm h Q e))

theorem count_orbits (k : ℕ) (pos : 0 < Q) (e : E n) :
    ∃ f : Fintype (Orbits G perm h k Q e), @Fintype.card _ f = 16 := by
  let t := orbitTags G perm h k pos e
  let f := Fintype.ofEquiv _ t
  exact ⟨f,(Fintype.card_congr t.symm).trans Edge.sixteen⟩

lemma to_pinned (R : Raw k m) (hr : Direct.Valid Q pole R) :
    ∃ P, Direct.Related R (pinned Q P) := by
  obtain ⟨f,hf,ha⟩ := Direct.normalize_anchors Q pole R.refs hr
  refine ⟨decode (fun i => f (R.point i)),f,hf,ha,fun i => ?_⟩
  simp only [pinned,Direct.fixed,read_decode]

theorem all_bands (pos : 0 < Q) (R : Raw k m) (hr : Direct.Valid Q pole R) :
    Above G perm h Q R ↔ ∃ e, Band G perm h Q e R := by
  obtain ⟨P,hp⟩ := to_pinned R hr
  constructor
  · intro a
    have hg := (above_pinned G perm h pos P).mp (above_inv G perm h Q hp a)
    obtain ⟨e,b⟩ := (levels G perm h pos P).mp hg
    exact ⟨e,band_inv G perm h Q e hp.symm ((band_pinned G perm h pos e P).mpr b)⟩
  · rintro ⟨e,b⟩;exact b.1

def repeated (R : Raw k m) :=
  ∃ (i j : ℕ) (l : i < j) (r : j ≤ m), R.point (idx m i (by omega)) = R.point (idx m j r)

theorem repeat_inv : Direct.Invariant (repeated (k:=k) (m:=m)) := by
  rintro R S ⟨f,hf,ha,hp⟩ ⟨i,j,l,r,e⟩
  exact ⟨i,j,l,r,by rw [← hp,← hp,e]⟩

lemma repeat_pinned (Q : ℝ) (P : Pose k m) : repeated (pinned Q P) ↔ clash P := by
  simp only [repeated,pinned,Direct.fixed,read_idx,clash,exists_prop]

def rawPattern (k : ℕ) (Q : ℝ) (S : E n → Prop) :=
  ∀ e (R : Raw k m), Direct.Valid Q pole R → Band G perm h Q e R → (repeated R ↔ S e)

theorem raw_iff (pos : 0 < Q) (k : ℕ) (S : E n → Prop) :
    rawPattern G perm h k Q S ↔ Edge.edges G perm h S := by
  rw [← pattern_iff G perm h pos k]
  constructor
  · intro a e P l
    exact (repeat_pinned Q P).symm.trans (a e _ (Direct.fixed_valid Q pole (read P))
      ((band_pinned G perm h pos e P).mpr l))
  · intro a e R hr b
    obtain ⟨P,hp⟩ := to_pinned R hr
    have l := (band_pinned G perm h pos e P).mp (band_inv G perm h Q e hp b)
    exact Iff.trans ⟨repeat_inv hp,repeat_inv hp.symm⟩ ((repeat_pinned Q P).trans (a e P l))

#print axioms rawVol_related
#print axioms count_orbits
#print axioms all_bands
#print axioms raw_iff

end Physical

end
end SignedWalk.Circle.Radix
