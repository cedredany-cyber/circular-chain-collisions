/-
Labelled anchors, arbitrary positions and their equivalence relation.
-/
import Direct

namespace SignedWalk.Circle.Direct
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
variable {k : ℕ} {I : Type}

def anchor (Q : ℝ) (w : State) : Option (Fin (k+1)) → Space k
  | none => (Bars.embed (Q*Bars.R₀) J,0)
  | some i => (Bars.O,fun j => Q*Bars.H*Bars.simplex w k i.val j.val)

/-- Raw data are unrelated to the gauge. The anchors include all k+1 poles
(one centre at k=0) and V₀, indexed by none. -/
structure Raw (k : ℕ) (I : Type) where
  refs : Option (Fin (k+1)) → Space k
  point : I → Space k

def Valid (Q : ℝ) (w : State) (P : Raw k I) : Prop :=
  ∀ i j, sd (P.refs i) (P.refs j) = sd (anchor Q w i) (anchor Q w j)
def fixed (Q : ℝ) (w : State) (p : I → Space k) : Raw k I := ⟨anchor Q w,p⟩
def Related (P R : Raw k I) : Prop :=
  ∃ f : Space k → Space k, Signed 1 f ∧ (∀ i, f (P.refs i) = R.refs i) ∧
    ∀ i, f (P.point i) = R.point i

lemma fixed_valid (Q : ℝ) (w : State) (p : I → Space k) :
    Valid Q w (fixed Q w p) := fun _ _ => rfl

variable {P R S : Raw k I}
theorem Related.refl (P : Raw k I) : Related P P :=
  ⟨_,Signed.ident,fun _ => rfl,fun _ => rfl⟩

theorem Related.symm (h : Related P R) : Related R P := by
  obtain ⟨f,hf,a,b⟩ := h
  obtain ⟨g,hg,hgf,_⟩ := hf.undo
  exact ⟨g,hg,fun i => by rw [← a,hgf],fun i => by rw [← b,hgf]⟩

theorem Related.trans (h : Related P R) (h' : Related R S) : Related P S := by
  obtain ⟨f,hf,a,b⟩ := h
  obtain ⟨g,hg,c,d⟩ := h'
  have r := hg.comp hf
  rw [one_mul] at r
  exact ⟨_,r,fun i => by simp only [a,c],fun i => by simp only [b,d]⟩

def same (Q : ℝ) (w : State) (F : Raw k I → Prop) :
    Setoid {P : Raw k I // Valid Q w P ∧ F P} where
  r P R := Related P.val R.val
  iseqv := ⟨fun _ => Related.refl _,fun h => h.symm,fun h j => h.trans j⟩

abbrev classes (Q : ℝ) (w : State) (F : Raw k I → Prop) := Quotient (same Q w F)

def Invariant (F : Raw k I → Prop) : Prop := ∀ {P R : Raw k I}, Related P R → F P → F R

end
end SignedWalk.Circle.Direct
