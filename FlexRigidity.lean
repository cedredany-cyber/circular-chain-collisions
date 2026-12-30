/-
No pinning of positions or of velocities. The first-variation equations
on the bars imply the same equations for every pair of labels.
-/
import FlexMotion

namespace SignedWalk.Circle.Direct.Flex
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
open Radix
open Radix.Physical hiding Raw
variable {k m : ℕ} {Q : ℝ} {w : State}

lemma polarize {f : Space k → Space k} {L : Space k →ₗ[ℝ] Space k} (hf : Signed 1 f)
    (hl : ∀ x, f x = L x + f 0) (x y : Space k) :
    ip (L x) (L y) = ip x y := by
  have move (a b : Space k) : sd (L a) (L b) = sd a b := by
    have hh := hf.metric a b
    rw [hl a,hl b,sd,add_sub_add_right_eq_sub] at hh
    exact hh
  have norm (a : Space k) : ip (L a) (L a) = ip a a := by
    have hh := move a 0
    simpa [sd] using hh
  have hh := move x y
  rw [sd_eq,sd_eq,norm,norm] at hh
  linarith

lemma first_iff {f : Space k → Space k} {L : Space k →ₗ[ℝ] Space k} (hf : Signed 1 f)
    (hl : ∀ x, f x = L x + f 0) (x y u v : Space k) :
    first (f x) (f y) (L u) (L v) ↔ first x y u v := by
  unfold first
  rw [hl x,hl y,add_sub_add_right_eq_sub,← map_sub,← map_sub,polarize hf hl]

abbrev Label (k m : ℕ) := Option (Fin (k+1)) ⊕ Ix m
def atLabel (P : Physical.Raw k m) : Label k m → Space k := Sum.elim P.refs P.point

/-- All bars in the input, with all velocities arbitrary. The k+1 poles and
the first chain vertex move as freely as the remaining vertices. -/
theorem free_rigidity {P V : Physical.Raw k m} {t : ℕ → State} (hQ : 0 < Q)
    (ht : ∀ i < m, (t i).val.2 ≠ 0)
    (hv : Valid Q pole P) (hp : Along P Q t) (hm : Motion P V) :
    ∀ i j, first (atLabel P i) (atLabel P j) (atLabel V i) (atLabel V j) := by
  obtain ⟨f,hf,ha⟩ := normalize_anchors Q pole P.refs hv
  obtain ⟨L,_,hl⟩ := hf.linear
  let p := fun u => f (P.point u)
  let W : Physical.Raw k m := ⟨fun i => L (V.refs i),fun u => L (V.point u)⟩
  have hr : Related P (fixed Q pole p) := ⟨f,hf,ha,fun _ => rfl⟩
  have hal := along_invariant Q t hr hp
  have hw : Motion (fixed Q pole p) W := by
    refine ⟨congrArg L hm.root,?_,?_,?_⟩
    · intro i j
      have hh := (first_iff hf hl _ _ _ _).mpr (hm.base i j)
      rw [ha,ha] at hh
      exact hh
    · intro u j
      have hh := (first_iff hf hl _ _ _ _).mpr (hm.spoke u j)
      rw [ha] at hh
      exact hh
    · exact fun u v h => (first_iff hf hl _ _ _ _).mpr (hm.edge u v h)
  obtain ⟨F,hF,hb,hc⟩ := fixed_euclidean hQ ht hal hw
  have agree (i : Label k m) : L (atLabel V i) = F (f (atLabel P i)) := by
    cases i with
    | inl i =>
      change L (V.refs i) = F (f (P.refs i))
      rw [ha,hb]
    | inr i => exact (hc i).symm
  intro i j
  apply (first_iff hf hl _ _ _ _).mp
  rw [agree,agree]
  exact hF _ _

theorem encoded_rigidity (I : Input) {P V : Physical.Raw k I.m} (hQ : 0 < Q)
    (hv : Valid Q pole P) (hp : Along P Q I.rotations) (hm : Motion P V) :
    ∀ i j, first (atLabel P i) (atLabel P j) (atLabel V i) (atLabel V j) :=
  free_rigidity hQ (fun i hi => (nondegenerate I i hi).ne') hv hp hm

#print axioms first_iff
#print axioms free_rigidity
#print axioms encoded_rigidity
end
end SignedWalk.Circle.Direct.Flex
