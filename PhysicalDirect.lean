import Physical
import DirectQuotient

/-!
Unpinned positions, with all measured lengths written in the finite
Euclidean space. The auxiliary anchor none is the already occurring
chain vertex V₀, identified by equality. Its repetition carries no
degree of freedom. The other anchors are precisely the labelled poles.
-/
namespace SignedWalk.Circle.Radix.Physical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
variable {k m : ℕ}

abbrev Ix (m : ℕ) := Fin (m+1) ⊕ Fin 4
abbrev Raw (k m : ℕ) := Direct.Raw k (Ix m)

def read (P : Pose k m) : Ix m → Vertex k :=
  Sum.elim P.seq ![P.A,P.B,P.C,P.D]
def decode (p : Ix m → Vertex k) : Pose k m :=
  ⟨p ∘ Sum.inl, p (.inr 0), p (.inr 1), p (.inr 2), p (.inr 3)⟩

lemma read_decode (p : Ix m → Vertex k) : read (decode p) = p := by
  funext i
  rcases i with i|i
  · rfl
  · fin_cases i <;> rfl
lemma decode_read (P : Pose k m) : decode (read P) = P := rfl

def pinned (Q : ℝ) (P : Pose k m) : Raw k m :=
  Direct.fixed Q pole (read P)

def gap (x y : Vertex k) := Real.sqrt (Direct.sd x y)

lemma gap_planar (x y : Vertex 0) : gap x y = d x.1 y.1 := by
  rw [← Real.sqrt_sq (pos x.1 y.1), square]
  simp [gap,Direct.sd,Direct.ip,Bars.dot,pow_two]

lemma dot_congr (x y : Bars.Vec) (n : ℕ) (h : ∀ i < n, x i = y i) :
    Bars.dot n x x = Bars.dot n y y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Bars.dot,Bars.dot,ih (fun i hi ↦ h i (by omega)),h n (by omega)]

lemma gap_spatial (x y : Vertex (k+1)) :
    gap x y = Bars.spatialDist k (expand x) (expand y) := by
  have he : Direct.extend (x.2 - y.2) = Bars.residual 1 (extend x.2) (extend y.2) := by
    funext j
    by_cases hj : j < k+1 <;> simp [Direct.extend,extend,Bars.residual,hj]
  simp only [gap,Direct.sd,Direct.ip,Prod.fst_sub,Prod.snd_sub,Bars.spatialDist,expand,
    square,he]
  simp only [pow_two]

lemma gap_pole (Q : ℝ) (x : Vertex k) (i : Fin (k+1)) :
    gap x (Direct.anchor Q pole (some i)) =
    Bars.poleDist k (Q*Bars.H) x.1 (extend x.2) (Bars.simplex pole k i.val) := by
  have hd : Bars.dot k (Direct.extend (x.2 - fun j : Fin k ↦ Q*Bars.H*Bars.simplex pole k i.val j.val))
      (Direct.extend (x.2 - fun j : Fin k ↦ Q*Bars.H*Bars.simplex pole k i.val j.val)) =
      Bars.dot k (Bars.residual (Q*Bars.H) (extend x.2) (Bars.simplex pole k i.val))
        (Bars.residual (Q*Bars.H) (extend x.2) (Bars.simplex pole k i.val)) := by
    apply dot_congr
    intro j hj
    simp [Direct.extend,extend,Bars.residual,hj]
  simp only [gap,Direct.sd,Direct.ip,Direct.anchor,Prod.fst_sub,Prod.snd_sub,
    Bars.poleDist,square,Bars.O,sub_zero,zero_sub,neg_sq,hd]
  simp only [pow_two]

lemma poleCoord_eq (Q : ℝ) (i : Fin (k+1)) :
    poleCoord Q i = coords (Direct.anchor Q pole (some i)) := by
  have he : Hull.dilate Q (Hull.actual pole k) i.val =
      extend (fun j : Fin k ↦ Q*Bars.H*Bars.simplex pole k i.val j.val) := by
    funext j
    by_cases hj : j < k <;>
      simp [Hull.dilate,Hull.actual,Hull.truncate,Hull.contractV,Hull.scaledPoles,
        extend,hj,Bars.H,mul_assoc]
  rw [poleCoord,he]
  rfl

/-- All spokes to the k+1 poles. For k=0, use the planar lengths. -/
def spokes (R : Raw k m) (Q r l : ℝ) (a : Ix m) :=
  ∀ j, gap (R.point a) (R.refs (some j)) = Q * (if k=0 then r else l)
def link (R : Raw k m) (a b : Ix m) := gap (R.point a) (R.point b)
def idx (m i : ℕ) (hi : i ≤ m) : Ix m := Sum.inl ⟨i, by omega⟩

open Bars in
def Along (R : Raw k m) (Q : ℝ) (rot : ℕ → State) :=
  R.point (idx m 0 (Nat.zero_le m)) = R.refs none ∧
  (∀ i (hi : i ≤ m), spokes R Q R₀ (365*H/c) (idx m i hi)) ∧
  spokes R Q a 348 (.inr 0) ∧
  spokes R Q b (373*H/c) (.inr 1) ∧
  spokes R Q c 373 (.inr 2) ∧
  spokes R Q b (373*H/c) (.inr 3) ∧
  (∀ i (hi : i < m), link R (idx m i hi.le) (idx m (i+1) hi) = Q*R₀*chord (rot i)) ∧
  link R (idx m 0 (Nat.zero_le m)) (.inr 0) = Q*(373*a/c) ∧
  link R (idx m 0 (Nat.zero_le m)) (.inr 1) = Q*(348*H/c) ∧
  link R (.inr 0) (.inr 2) = Q*365 ∧
  link R (idx m m le_rfl) (.inr 3) = Q*(348*H/c)

theorem along_invariant (Q : ℝ) (rot : ℕ → State) :
    Direct.Invariant (k:=k) (I:=Ix m) (fun R ↦ Along R Q rot) := by
  rintro R S ⟨f,hf,hr,hp⟩ h
  have sp (r l : ℝ) (a : Ix m) : spokes S Q r l a ↔ spokes R Q r l a := by
    simp only [spokes, gap, ← hr, ← hp, hf.metric]
  have ln (a b : Ix m) : link S a b = link R a b := by
    rw [link,link,←hp,←hp,gap,gap,hf.metric]
  unfold Along at h ⊢
  simp only [ln,sp]
  exact ⟨by rw [←hp,←hr,h.1],h.2⟩

lemma read_idx (P : Pose k m) (i : ℕ) (h : i ≤ m) : read P (idx m i h) = P.atN i :=
  by rw [Pose.atN,dite_eq_left h]; rfl

lemma read_A (P : Pose k m) : read P (.inr 0) = P.A := rfl
lemma read_B (P : Pose k m) : read P (.inr 1) = P.B := rfl
lemma read_C (P : Pose k m) : read P (.inr 2) = P.C := rfl
lemma read_D (P : Pose k m) : read P (.inr 3) = P.D := rfl

lemma spokes_plane (P : Pose 0 m) (Q r l : ℝ) (a : Ix m) :
    spokes (pinned Q P) Q r l a ↔ d Bars.O (read P a).1 = Q*r := by
  have hyp : d (read P a).1 Bars.O = d Bars.O (read P a).1 := ambient.symm _ _
  simp [spokes,pinned,Direct.fixed,Direct.anchor,gap_planar,hyp]

lemma spokes_spatial (P : Pose (k+1) m) (Q r l : ℝ) (a : Ix m) :
    spokes (pinned Q P) Q r l a ↔
      Bars.lifted pole k Q l (read P a).1 (extend (read P a).2) := by
  simp only [spokes, pinned, Direct.fixed, gap_pole, Nat.succ_ne_zero, ite_false, Bars.lifted]
  constructor
  · intro h i hi
    exact h ⟨i,by omega⟩
  · intro h i
    exact h i.val (by omega)

lemma pinned_link (P : Pose k m) (Q : ℝ) (a b : Ix m) :
    link (pinned Q P) a b = gap (read P a) (read P b) := rfl

lemma pinned_root (P : Pose k m) (Q : ℝ) :
    (pinned Q P).point (idx m 0 (Nat.zero_le m)) = (pinned Q P).refs none ↔
      P.plan 0 = Bars.embed (Q*Bars.R₀) J ∧ (P.atN 0).2 = 0 := by
  change read P (idx m 0 (Nat.zero_le m)) = Direct.anchor Q pole none ↔ _
  rw [read_idx,Direct.anchor,Prod.ext_iff]
  rfl

theorem along_iff {Q : ℝ} (hQ : 0 < Q) (rot : ℕ → State) (P : Pose k m) :
    Along (pinned Q P) Q rot ↔ Frame Q rot P := by
  cases k with
  | zero =>
    simp only [Along, pinned_root, spokes_plane, pinned_link, read_idx, read_A,
      read_B, read_C, read_D, gap_planar, Frame, Bars.Framework, Bars.Chain, Bars.Ray,
      Pose.plan, Pose.p, expand]
    have hz : (P.atN 0).2 = 0 := Subsingleton.elim _ _
    simp only [hz,and_true]
    tauto
  | succ k =>
    simp only [Along, pinned_root, spokes_spatial, pinned_link, read_idx, read_A,
      read_B, read_C, read_D, gap_spatial]
    constructor
    · rintro ⟨⟨a,_⟩,rest⟩
      exact ⟨a,rest⟩
    · intro h
      have hf := ((frame_iff hQ rot P).mp h).1
      have hz : (P.atN 0).2 = 0 := by
        rw [Pose.atN,dite_eq_left (Nat.zero_le _)]
        exact hf.1 _
      rw [Frame] at h
      exact ⟨⟨h.1,hz⟩,h.2⟩

#print axioms gap_spatial
#print axioms gap_pole
#print axioms along_invariant
#print axioms along_iff
#print axioms poleCoord_eq

def rawPoints (R : Raw k m) : Set (Vertex k) :=
  Set.range R.point ∪ Set.range (fun i ↦ R.refs (some i))
def verts (R : Raw k m) : Set (Fin (k+2) → ℝ) :=
  coords '' rawPoints R

theorem rawPoints_map {R S : Raw k m} {f : Vertex k → Vertex k}
    (hr : ∀ i, f (R.refs i) = S.refs i) (hp : ∀ i, f (R.point i) = S.point i) :
    f '' rawPoints R = rawPoints S := by
  ext x
  constructor
  · rintro ⟨_,(⟨i,rfl⟩|⟨i,rfl⟩),rfl⟩
    · exact .inl ⟨i,(hp i).symm⟩
    · exact .inr ⟨i,(hr _).symm⟩
  · rintro (⟨i,rfl⟩|⟨i,rfl⟩)
    · exact ⟨_,.inl ⟨i,rfl⟩,hp _⟩
    · exact ⟨_,.inr ⟨i,rfl⟩,hr _⟩

lemma read_range (P : Pose k m) (x : Vertex k) :
    x ∈ Set.range (read P) ↔ named P x := by
  constructor
  · rintro ⟨i,rfl⟩
    rcases i with i|i
    · exact .inr (.inr (.inr (.inr ⟨i,rfl⟩)))
    · fin_cases i
      · exact .inl rfl
      · exact .inr (.inl rfl)
      · exact .inr (.inr (.inl rfl))
      · exact .inr (.inr (.inr (.inl rfl)))
  · rintro (rfl|rfl|rfl|rfl|⟨i,rfl⟩)
    · exact ⟨.inr 0,rfl⟩
    · exact ⟨.inr 1,rfl⟩
    · exact ⟨.inr 2,rfl⟩
    · exact ⟨.inr 3,rfl⟩
    · exact ⟨.inl i,rfl⟩

theorem verts_pinned (Q : ℝ) (P : Pose k m) :
    verts (pinned Q P) = vertices Q P := by
  ext z
  constructor
  · rintro ⟨x,h,rfl⟩
    rcases h with hp|⟨i,rfl⟩
    · exact .inl ⟨_,(read_range P x).mp hp,rfl⟩
    · exact .inr ⟨i,poleCoord_eq Q i⟩
  · rintro (⟨x,h,rfl⟩|⟨i,rfl⟩)
    · exact ⟨_,.inl ((read_range P x).mpr h),rfl⟩
    · exact ⟨_,.inr ⟨i,rfl⟩,(poleCoord_eq Q i).symm⟩

def pinnedEquiv (Q : ℝ) (F : Raw k m → Prop) :
    {P : Pose k m // F (pinned Q P)} ≃
      {p : Ix m → Vertex k // F (Direct.fixed Q pole p)} where
  toFun P := ⟨read P.val,P.property⟩
  invFun p := ⟨decode p.val, by rw [pinned,read_decode]; exact p.property⟩
  left_inv P := Subtype.ext (decode_read _)
  right_inv p := Subtype.ext (read_decode _)

def classesEquiv {Q : ℝ} (hQ : 0 < Q) (F : Raw k m → Prop) (hF : Direct.Invariant F) :
    {P : Pose k m // F (pinned Q P)} ≃ Direct.classes Q pole F :=
  (pinnedEquiv Q F).trans (Direct.reduce hQ pole pole_pos.ne' F hF).symm

/-- All direct congruence classes fulfilling an additional measurement
condition. Pole lengths, V₀ and all actual bars are included. -/
abbrev Classes (Q : ℝ) (rot : ℕ → State) (S : Raw k m → Prop) :=
  Direct.classes Q pole (fun R ↦ Along R Q rot ∧ S R)

def pinClasses {Q : ℝ} (hQ : 0 < Q) (rot : ℕ → State) (S : Raw k m → Prop)
    (inv : Direct.Invariant S) :
    {P : Pose k m // Frame Q rot P ∧ S (pinned Q P)} ≃ Classes Q rot S :=
  let F : Raw k m → Prop := fun R ↦ Along R Q rot ∧ S R
  let hi : Direct.Invariant F := fun h hr ↦ ⟨along_invariant Q rot h hr.1, inv h hr.2⟩
  (Equiv.subtypeEquivRight (fun P ↦ and_congr_left' (along_iff hQ rot P).symm)).trans
    (classesEquiv hQ F hi)

open Codes.Graph
variable {U : Type} [Fintype U] {n : ℕ} (G : Inc U n) {o : ℕ → Col U n} (perm : Codes.Ordered m o)
variable {q : ℝ} (h : (Edge.enc G perm).Admissible q)

def transportClasses {Q : ℝ} (hQ : 0 < Q) (e : E n) (S : Raw k m → Prop)
    (inv : Direct.Invariant S)
    (eq : ∀ P : Pose k m, Frame Q ((Edge.enc G perm).book q h).rotations P →
      (S (pinned Q P) ↔ Hull.T2 ((Edge.enc G perm).book q h).γ < (project Q P).area ∧
        (project Q P).area = Edge.score G perm q e)) :
    Edge.Tag ≃ Classes Q ((Edge.enc G perm).book q h).rotations S :=
  (transport G perm h hQ e (fun P ↦ Frame Q ((Edge.enc G perm).book q h).rotations P ∧
      S (pinned Q P)) (fun P ↦ and_congr_right (eq P))).trans (pinClasses hQ _ S inv)

#print axioms rawPoints_map
#print axioms verts_pinned
#print axioms classesEquiv
#print axioms pinClasses
#print axioms transportClasses

end
end SignedWalk.Circle.Radix.Physical

