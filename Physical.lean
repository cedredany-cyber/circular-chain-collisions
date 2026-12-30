import Count
import IntegerBarsScale
import Coordinates
import Joined

/-!
Physical poses in the pole gauge. There are exactly k transverse coordinates
and m+1 chain positions, with both endpoints included. The zero extensions
are derived functions for applying the bar lemmas, never state variables.
The k+1 pole positions are fixed. In dimension two the single pole is O.
-/
namespace SignedWalk.Circle.Radix.Physical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

abbrev Vertex (k : ℕ) := Plane × (Fin k → ℝ)

@[ext] structure Pose (k m : ℕ) where
  seq : Fin (m+1) → Vertex k
  A : Vertex k
  B : Vertex k
  C : Vertex k
  D : Vertex k

variable {k m : ℕ}
def extend (x : Fin k → ℝ) (i : ℕ) := if h : i < k then x ⟨i,h⟩ else 0
def expand (x : Vertex k) : Bars.Vertex := (x.1,extend x.2)
def Pose.atN (P : Pose k m) (i : ℕ) : Vertex k :=
  if h : i ≤ m then P.seq ⟨i,by omega⟩ else 0
def Pose.p (P : Pose k m) (i : ℕ) : Bars.Vertex := expand (P.atN i)
def Pose.plan (P : Pose k m) (i : ℕ) : Plane := (P.p i).1

@[simp] theorem atN_fin (P : Pose k m) (i : Fin (m+1)) :
    P.atN i.val = P.seq i := dite_eq_left (show i.val ≤ m by omega)

/-- Exact distance equations with V₀ and all poles pinned.
Flatness is a consequence in positive transverse dimension. -/
def Frame (Q : ℝ) (rot : ℕ → State) {m : ℕ} : {k : ℕ} → Pose k m → Prop
  | 0, P => Bars.Framework Q rot m P.plan P.A.1 P.B.1 P.C.1 P.D.1
  | k+1, P => Bars.Spatial pole k Q rot m P.p (expand P.A) (expand P.B)
      (expand P.C) (expand P.D)

def Flat (P : Pose k m) : Prop :=
  (∀ i, (P.seq i).2 = 0) ∧ P.A.2 = 0 ∧ P.B.2 = 0 ∧ P.C.2 = 0 ∧ P.D.2 = 0

def project (Q : ℝ) (P : Pose k m) : Edge.Pose m :=
  ⟨fun i ↦ IntegerBars.normalize Q (P.seq i).1,
   IntegerBars.normalize Q P.A.1, IntegerBars.normalize Q P.B.1,
   IntegerBars.normalize Q P.C.1, IntegerBars.normalize Q P.D.1⟩

def up (k : ℕ) (Q : ℝ) (p : Plane) : Vertex k := (Bars.scale Q p,0)
def lift (k : ℕ) (Q : ℝ) (P : Edge.Pose m) : Pose k m :=
  ⟨up k Q ∘ P.seq,up k Q P.A,up k Q P.B,up k Q P.C,up k Q P.D⟩

lemma flat_zero (P : Pose 0 m) : Flat P :=
  ⟨fun _ ↦ Subsingleton.elim _ _,Subsingleton.elim _ _,Subsingleton.elim _ _,
    Subsingleton.elim _ _,Subsingleton.elim _ _⟩

lemma expand_flat (x : Vertex (k+1)) : Bars.flat k (expand x) ↔ x.2 = 0 := by
  constructor
  · intro h
    funext j
    simpa [expand,extend,j.isLt] using h j.val j.isLt
  · intro h i hi
    simp [expand,extend,h]

lemma all_flat (P : Pose (k+1) m) :
    Bars.AllFlat k m P.p (expand P.A) (expand P.B) (expand P.C) (expand P.D) ↔ Flat P := by
  simp only [Bars.AllFlat,Pose.p,expand_flat,Flat]
  apply and_congr_left'
  constructor
  · intro h j
    simpa using h j.val (by omega)
  · intro h i hi
    rw [Pose.atN,dite_eq_left hi]
    apply h

lemma frame_plan {Q : ℝ} (hQ : 0 < Q) (rot : ℕ → State) (P : Pose k m) :
    Frame Q rot P ↔ Flat P ∧ Bars.Framework Q rot m P.plan P.A.1 P.B.1 P.C.1 P.D.1 := by
  cases k with
  | zero => exact (and_iff_right (flat_zero P)).symm
  | succ k =>
    rw [Frame, Bars.spatial_iff pole pole_pos.ne' k hQ, all_flat]
    rfl

theorem project_p (Q : ℝ) (P : Pose k m) :
    (project Q P).p = IntegerBars.projection Q P.plan := by
  funext i
  by_cases h : i ≤ m <;>
    simp [Edge.Pose.p,project,IntegerBars.projection,Pose.plan,Pose.p,expand,Pose.atN,
      IntegerBars.normalize,Bars.O,h]

theorem frame_iff {Q : ℝ} (hQ : 0 < Q) (rot : ℕ → State) (P : Pose k m) :
    Frame Q rot P ↔ Flat P ∧
      Bars.Framework 1 rot m (project Q P).p (project Q P).A (project Q P).B
        (project Q P).C (project Q P).D := by
  rw [frame_plan hQ, IntegerBars.normalize_frame hQ, project_p]
  rfl

theorem flat_lift (k : ℕ) (Q : ℝ) (P : Edge.Pose m) : Flat (lift k Q P) :=
  ⟨fun _ ↦ rfl,rfl,rfl,rfl,rfl⟩

theorem project_lift {Q : ℝ} (hQ : 0 < Q) (k : ℕ) (P : Edge.Pose m) :
    project Q (lift k Q P) = P := by
  have inv (p : Plane) : IntegerBars.normalize Q (Bars.scale Q p) = p :=
    (IntegerBars.normalize_iff hQ _ _).mpr rfl
  cases P
  simp [project,lift,up,inv]

lemma up_after {Q : ℝ} (hQ : 0 < Q) (x : Vertex k) (hx : x.2 = 0) :
    up k Q (IntegerBars.normalize Q x.1) = x :=
  Prod.ext (IntegerBars.unscale hQ _) hx.symm

theorem lift_project {Q : ℝ} (hQ : 0 < Q) (P : Pose k m) (hp : Flat P) :
    lift k Q (project Q P) = P :=
  Pose.ext (funext fun i ↦ up_after hQ _ (hp.1 i))
    (up_after hQ _ hp.2.1) (up_after hQ _ hp.2.2.1) (up_after hQ _ hp.2.2.2.1)
    (up_after hQ _ hp.2.2.2.2)

theorem lift_frame {Q : ℝ} (hQ : 0 < Q) (k : ℕ) (rot : ℕ → State) (P : Edge.Pose m) :
    Frame Q rot (lift k Q P) ↔ Bars.Framework 1 rot m P.p P.A P.B P.C P.D := by
  rw [frame_iff hQ,project_lift hQ,and_iff_right (flat_lift k Q P)]

#print axioms frame_iff
#print axioms project_lift
#print axioms lift_project
#print axioms lift_frame

/-- All named nonpoles, in their physical coordinates. -/
def named (P : Pose k m) (x : Vertex k) : Prop :=
  x=P.A ∨ x=P.B ∨ x=P.C ∨ x=P.D ∨ ∃ i, x=P.seq i

def coords (x : Vertex k) := Hull.coord k x.1 (extend x.2)
def poleCoord (Q : ℝ) (i : Fin (k+1)) :=
  Hull.coord k Hull.noPoint (Hull.dilate Q (Hull.actual pole k) i.val)

def vertices (Q : ℝ) (P : Pose k m) : Set (Fin (k+2) → ℝ) :=
  {z | (∃ x, named P x ∧ coords x = z) ∨ ∃ i : Fin (k+1), poleCoord Q i = z}

lemma named_iff (P : Pose k m) (hf : Flat P) (x : Vertex k) :
    named P x ↔ Input.labels P.plan m P.A.1 P.B.1 P.C.1 P.D.1 x.1 ∧ x.2 = 0 := by
  constructor
  · rintro (rfl|rfl|rfl|rfl|⟨i,rfl⟩)
    · exact ⟨.inl rfl,hf.2.1⟩
    · exact ⟨.inr (.inl rfl),hf.2.2.1⟩
    · exact ⟨.inr (.inr (.inl rfl)),hf.2.2.2.1⟩
    · exact ⟨.inr (.inr (.inr (.inl rfl))),hf.2.2.2.2⟩
    · exact ⟨.inr (.inr (.inr (.inr ⟨i.val,by omega,by simp [Pose.plan,Pose.p,expand]⟩))),hf.1 i⟩
  · rintro ⟨h,hz⟩
    rcases h with ha|hb|hc|hd|⟨i,hi,he⟩
    · exact .inl (Prod.ext ha (hz.trans hf.2.1.symm))
    · exact .inr (.inl (Prod.ext hb (hz.trans hf.2.2.1.symm)))
    · exact .inr (.inr (.inl (Prod.ext hc (hz.trans hf.2.2.2.1.symm))))
    · exact .inr (.inr (.inr (.inl (Prod.ext hd (hz.trans hf.2.2.2.2.symm)))))
    · rw [Pose.plan,Pose.p,Pose.atN,dite_eq_left hi] at he
      exact .inr (.inr (.inr (.inr ⟨⟨i,by omega⟩,Prod.ext he (hz.trans (hf.1 _).symm)⟩)))

lemma coord_flat (x : Vertex k) (hx : x.2 = 0) :
    coords x = Hull.coord k x.1 Hull.noVec := by
  have he : extend x.2 = Hull.noVec := by funext j; simp [extend,hx,Hull.noVec]
  rw [coords,he]

theorem vertices_eq (Q : ℝ) (P : Pose k m) (hf : Flat P) :
    vertices Q P = Hull.coordVertices k (Hull.poleSet k (Hull.dilate Q (Hull.actual pole k)))
      (Input.labels P.plan m P.A.1 P.B.1 P.C.1 P.D.1) := by
  ext z
  constructor
  · rintro (⟨x,h,rfl⟩|⟨i,rfl⟩)
    · obtain ⟨hp,hx⟩ := (named_iff P hf x).mp h
      exact .inl ⟨_,hp,(coord_flat x hx).symm⟩
    · exact .inr ⟨_,⟨i.val,by omega,rfl⟩,rfl⟩
  · rintro (⟨p,h,rfl⟩|⟨v,⟨i,hi,rfl⟩,rfl⟩)
    · exact .inl ⟨(p,0),(named_iff P hf _).mpr ⟨h,rfl⟩,coord_flat _ rfl⟩
    · exact .inr ⟨⟨i,by omega⟩,rfl⟩

#print axioms vertices_eq

open Codes.Graph
variable {U : Type} [Fintype U] {n : ℕ} (G : Inc U n) {o : ℕ → Col U n} (perm : Codes.Ordered m o)
variable {q : ℝ} (h : (Edge.enc G perm).Admissible q)

/-- Membership in the selected fibre, in a fully finite placement. -/
def Selected (Q : ℝ) (e : E n) (P : Pose k m) :=
  let I := (Edge.enc G perm).book q h
  Frame Q I.rotations P ∧ Hull.T2 I.γ < (project Q P).area ∧
    (project Q P).area = Edge.score G perm q e

abbrev Fibre (k : ℕ) (Q : ℝ) (e : E n) :=
  {P : Pose k m // Selected G perm h Q e P}

theorem selected_iff {Q : ℝ} (hQ : 0 < Q) (e : E n) (P : Pose k m) :
    Selected G perm h Q e P ↔
      Flat P ∧ Edge.win G perm h (project Q P) ∧ (project Q P).area = Edge.score G perm q e := by
  simp only [Selected, frame_iff hQ, Edge.win, and_assoc]

def normalized (k : ℕ) {Q : ℝ} (hQ : 0 < Q) (e : E n) :
    Fibre G perm h k Q e ≃ Edge.Fibre G perm h e where
  toFun P := ⟨project Q P.val,((selected_iff G perm h hQ e P.val).mp P.property).2⟩
  invFun P := ⟨lift k Q P.val,(selected_iff G perm h hQ e _).mpr
    ⟨flat_lift _ _ _,by rw [project_lift hQ]; exact P.property⟩⟩
  left_inv P := Subtype.ext (lift_project hQ _ ((selected_iff G perm h hQ e _).mp P.property).1)
  right_inv P := Subtype.ext (project_lift hQ k _)

def exact_fibre (k : ℕ) {Q : ℝ} (hQ : 0 < Q) (e : E n) :
    Edge.Tag ≃ Fibre G perm h k Q e :=
  (Edge.exact_fibre G perm h e).trans (normalized G perm h k hQ e).symm

theorem cardinal (k : ℕ) {Q : ℝ} (hQ : 0 < Q) (e : E n) :
    ∃ f : Fintype (Fibre G perm h k Q e), @Fintype.card _ f = 16 :=
  let t := exact_fibre G perm h k hQ e
  let f := Fintype.ofEquiv _ t
  ⟨f,(Fintype.card_congr t.symm).trans Edge.sixteen⟩

/-- Transport to any equivalent condition, in particular one evaluated
using the Lebesgue volume of the hull of the physical vertex set. -/
def transport {Q : ℝ} (hQ : 0 < Q) (e : E n) (R : Pose k m → Prop)
    (hR : ∀ P, R P ↔ Selected G perm h Q e P) :
    Edge.Tag ≃ {P // R P} :=
  (exact_fibre G perm h k hQ e).trans (Equiv.subtypeEquivRight fun P ↦ (hR P).symm)

#print axioms normalized
#print axioms exact_fibre
#print axioms cardinal
#print axioms transport

end
end SignedWalk.Circle.Radix.Physical

