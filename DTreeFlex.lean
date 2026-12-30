import DTreeMetric
import FlexRigidity

/-!
Infinitesimal rigidity with each bar tested once. The pole anchor none
has the velocity of V₀ and is not included in the label type.
-/
namespace SignedWalk.Circle.Radix.DTree
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
open Physical Direct.Flex
variable {k m : ℕ} {Q : ℝ}

def Flexes (f w : Node k m → Vertex k) :=
  ∀ e : Bar k m, first (f e.val.1) (f e.val.2) (w e.val.1) (w e.val.2)

lemma reversed {p q u v : Vertex k} (h : first p q u v) : first q p v u := by
  unfold first at *
  rw [← neg_sub p q,← neg_sub u v,← neg_one_smul ℝ (p-q),
    ← neg_one_smul ℝ (u-v),Direct.smulL,Direct.smulR,h]
  ring

lemma motion_of {f w : Node k m → Vertex k} (h : Flexes f w) :
    Motion (realize f) (realize w) := by
  refine ⟨rfl,?_,fun u i => reversed (h ⟨(.inl i,.inr u),trivial⟩),
    fun u v he => h ⟨(.inr u,.inr v),(branch _ _).mpr he⟩⟩
  rintro (_|i) (_|j)
  · simp [first]
  · exact reversed (h ⟨(.inl j,.inr (root m)),trivial⟩)
  · exact h ⟨(.inl i,.inr (root m)),trivial⟩
  · rcases lt_trichotomy i.val j.val with hlt|heq|hgt
    · exact h ⟨(.inl i,.inl j),hlt⟩
    · rw [Fin.ext heq]; simp [first]
    · exact reversed (h ⟨(.inl j,.inl i),hgt⟩)

lemma realize_iff (hQ : 0 < Q) (f : Node k m → Vertex k) (t : ℕ → State) :
    (Direct.Valid Q pole (realize f) ∧ Along (realize f) Q t) ↔ Measured f Q t := by
  rw [measured_iff hQ,position_realize]
  exact ⟨And.right,fun hm => ⟨rfl,hm⟩⟩

theorem rigidity (I : Input) (hQ : 0 < Q) {f w : Node k I.m → Vertex k}
    (hm : Measured f Q I.rotations) (hw : Flexes f w) :
    ∀ x y, first (f x) (f y) (w x) (w y) := by
  obtain ⟨hv,ha⟩ := (realize_iff hQ _ _).mpr hm
  have hh := encoded_rigidity I hQ hv ha (motion_of hw)
  rintro (i|u) (j|v)
  · exact hh (.inl (some i)) (.inl (some j))
  · exact hh (.inl (some i)) (.inr v)
  · exact hh (.inr u) (.inl (some j))
  · exact hh (.inr u) (.inr v)

#print axioms motion_of
#print axioms rigidity
end
end SignedWalk.Circle.Radix.DTree

