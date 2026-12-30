/-
Quotient by orientation-preserving Euclidean isometries, with arbitrary
additional invariant constraints on the labelled configurations.
-/
import DirectAnchor

namespace SignedWalk.Circle.Direct
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
variable {k : ℕ} {I : Type}

theorem related_iff (P R : Raw k I) :
    Related P R ↔ ∃ f, proper f ∧ (∀ i, f (P.refs i) = R.refs i) ∧
      ∀ i, f (P.point i) = R.point i := by
  simp only [Related,proper_iff]

variable {Q : ℝ} {w : State}
theorem fixed_related (hQ : 0 < Q) (hw : w.val.2 ≠ 0) (p q : I → Space k) :
    Related (fixed Q w p) (fixed Q w q) ↔ p=q := by
  constructor
  · rintro ⟨f,hf,ha,hp⟩
    have he := direct_stabilizer hQ hw hf.proper ha
    subst f
    exact funext hp
  · rintro rfl
    exact Related.refl _

def put (Q : ℝ) (w : State) (F : Raw k I → Prop)
    (p : {p : I → Space k // F (fixed Q w p)}) : classes Q w F :=
  Quotient.mk (same Q w F) ⟨fixed Q w p.val, fixed_valid Q w p.val,p.property⟩

theorem put_bijective (hQ : 0 < Q) (w : State) (hw : w.val.2 ≠ 0)
    (F : Raw k I → Prop) (hF : Invariant F) :
    Function.Bijective (put Q w F) := by
  constructor
  · intro p q he
    exact Subtype.ext ((fixed_related hQ hw _ _).mp (Quotient.exact he))
  · intro X
    induction X using Quotient.inductionOn with
    | _ P =>
      obtain ⟨f,hf,ha⟩ := normalize_anchors Q w P.val.refs P.property.1
      let p := fun i => f (P.val.point i)
      have hr : Related P.val (fixed Q w p) := ⟨f,hf,ha,fun _ => rfl⟩
      exact ⟨⟨p,hF hr P.property.2⟩,Quotient.sound hr.symm⟩

def reduce (hQ : 0 < Q) (w : State) (hw : w.val.2 ≠ 0)
    (F : Raw k I → Prop) (hF : Invariant F) :
    classes Q w F ≃ {p : I → Space k // F (fixed Q w p)} :=
  (Equiv.ofBijective (put Q w F) (put_bijective hQ w hw F hF)).symm

#print axioms fixed_related
#print axioms put_bijective
#print axioms reduce
end
end SignedWalk.Circle.Direct
