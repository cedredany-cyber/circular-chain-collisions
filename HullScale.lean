import HullCertificate
namespace SignedWalk.Circle.Hull
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

def dilate (Q : ℝ) (P : ℕ → Vec) (i : ℕ) := contractV Q (P i)
def stretch (Q : ℝ) (f : Fan) : Fan :=
  f.map fun z => (contract Q z.1,contract Q z.2)

theorem joined_scale (Q : ℝ) (k : ℕ) (P : ℕ → Vec) (p q : Plane) :
    joined k (dilate Q P) (contract Q p) (contract Q q) =
      fun i j => Q * joined k P p q i j := by
  funext i j
  rcases i with _|_|i <;> rcases j with _|_|j <;>
    simp [joined,contract,dilate,contractV,poles]; ring

theorem fanVol_scale {Q : ℝ} (pos : 0 < Q) (k : ℕ) (P : ℕ → Vec) (f : Fan) :
    fanVol k (dilate Q P) (stretch Q f) = Q^(k+2) * fanVol k P f := by
  induction f with
  | nil => simp [stretch,fanVol]
  | cons a t ih =>
    rcases a with ⟨p,q⟩
    change fanVol k _ ((contract Q p, contract Q q)::stretch Q t) = _
    rw [fanVol,fanVol,ih,joined_scale,lap_scale,abs_mul,abs_of_pos (pow_pos pos _)]
    ring

def image (Q : ℝ) (S : Plane → Prop) (x : Plane) := ∃ p, S p ∧ x=contract Q p

theorem scaled_full (Q : ℝ) (k : ℕ) (P : ℕ → Vec) (S : Plane → Prop)
    (x : Plane) (y : Vec) :
    full (poleSet k (dilate Q P)) (image Q S) x y ↔
      ∃ p v, full (poleSet k P) S p v ∧ x=contract Q p ∧ y=contractV Q v := by
  have p0 : contract Q noPoint = noPoint := by simp [contract,noPoint]
  have v0 : contractV Q noVec = noVec := by funext i; simp [contractV,noVec]
  have cp (t : ℝ) (p q : Plane) :
      blend t (contract Q p) (contract Q q) = contract Q (blend t p q) := by
    apply Prod.ext <;> dsimp [blend,contract] <;> ring
  have cv (t : ℝ) (p q : Vec) :
      vmix t (contractV Q p) (contractV Q q) = contractV Q (vmix t p q) := by
    funext j;dsimp [vmix,contractV];ring
  constructor
  · intro h
    induction h with
    | plane h =>
      obtain ⟨p,hp,rfl⟩ := h
      exact ⟨p,noVec,.plane hp,rfl,v0.symm⟩
    | pole h =>
      obtain ⟨i,hi,rfl⟩ := h
      exact ⟨noPoint,P i,.pole ⟨i,hi,rfl⟩,p0.symm,rfl⟩
    | join _ _ a b j l =>
      obtain ⟨p,v,hp,rfl,rfl⟩ := j
      obtain ⟨q,w,hq,rfl,rfl⟩ := l
      exact ⟨_,_,.join hp hq a b,cp _ _ _,cv _ _ _⟩
  · rintro ⟨p,v,h,rfl,rfl⟩
    induction h with
    | plane h =>
      rw [v0]
      exact .plane ⟨_,h,rfl⟩
    | pole h =>
      rw [p0]
      obtain ⟨i,hi,rfl⟩ := h
      exact .pole ⟨i,hi,rfl⟩
    | join _ _ a b j l =>
      rw [← cp,← cv]
      exact .join j l a b

/-- The polar hull already contains the zero vector, so the extra planar
centre inherited from the plane can be removed in every dimension. -/
theorem remove_centre (w : State) (wc : w.val.1 < 0) (k : ℕ)
    (A B C X Y : ℝ) (V : Plane → Prop) (x : Plane) (y : Vec) :
    full (poleSet k (actual w k)) (vertices A B C X Y V) x y ↔
    full (poleSet k (actual w k))
      (fun p => p=(A,0) ∨ p=(B,0) ∨ p=(0,C) ∨ p=(X,Y) ∨ V p) x y := by
  rw [← insert_origin (x:=x) (y:=y) (S:=fun p => p=(A,0) ∨ p=(B,0) ∨ p=(0,C) ∨ p=(X,Y) ∨ V p)
    (center w wc k)]
  have e : vertices A B C X Y V = withOrigin
      (fun p => p=(A,0) ∨ p=(B,0) ∨ p=(0,C) ∨ p=(X,Y) ∨ V p) := by
    funext p
    exact propext or_comm
  rw [e]

def scaledBlocks (Q : ℝ) (P : Vec → Prop) (L R s v K : ℝ) (x : Plane) (y : Vec) :=
  ∃ p a, blocks P L R s v K p a ∧ x=contract Q p ∧ y=contractV Q a

theorem physical_selection {Q : ℝ} (pos : 0 < Q) (k : ℕ) (w : State)
    (wc : w.val.1 < 0) (ws : 0 < w.val.2)
    {A B C X Y z γ : ℝ} {V : Plane → Prop}
    (ha : |A| = a) (hb : |B| = b) (hc : |C| = c)
    (xd : |X| ≤ 1) (height : |Y| = b*z) (high : b-1 < b*z) (up : z ≤ 1)
    (vs : ∀ p, V p → strip p) (small : b*γ^2 < 8) :
    let T := actual w k
    let P := poleSet k T
    let S := fun p : Plane => p=(A,0) ∨ p=(B,0) ∨ p=(0,C) ∨ p=(X,Y) ∨ V p
    let W := full (poleSet k (dilate Q T)) (image Q S)
    ∃ L R s v K, 225 ≤ L ∧ 225 ≤ R ∧ 225 ≤ K ∧ |v| ≤ 1 ∧ (s=1 ∨ s= -1) ∧
      (∀ x y, W x y → scaledBlocks Q P L R s v K x y) ∧
      (favourable A B C Y →
         (∀ x y, scaledBlocks Q P L R s v K x y → W x y) ∧
         fanVol k (dilate Q T) (stretch Q (coneFan L R 0 c v K s)) =
           Q^(k+2) * (factor k T * ((a+b)*(c+b*z)/2))) ∧
      (Q^(k+2) * (factor k T * T2 γ) <
         fanVol k (dilate Q T) (stretch Q (coneFan L R 0 c v K s)) ↔
        favourable A B C Y ∧ 1-γ^2/8 < z) := by
  dsimp only
  obtain ⟨L,R,s,v,K,l,r,h,off,sg,cover,exactHull,threshold⟩ :=
    geometric_selection k w wc ws ha hb hc xd height high up vs small
  refine ⟨L,R,s,v,K,l,r,h,off,sg,?_,?_,?_⟩
  · intro x y g
    obtain ⟨p,a,hp,e,f⟩ := (scaled_full Q k _ _ x y).mp g
    exact ⟨p,a,cover _ _ ((remove_centre w wc k A B C X Y V _ _).mpr hp),e,f⟩
  · intro fav
    obtain ⟨back,vol⟩ := exactHull fav
    constructor
    · rintro x y ⟨p,a,hp,e,f⟩
      apply (scaled_full Q k _ _ _ _).mpr
      exact ⟨p,a,(remove_centre w wc k A B C X Y V _ _).mp (back _ _ hp),e,f⟩
    · rw [fanVol_scale pos,vol]
  · rw [fanVol_scale pos,mul_lt_mul_iff_right₀ (pow_pos pos _)]
    exact threshold

#print axioms fanVol_scale
#print axioms scaled_full
#print axioms remove_centre
#print axioms physical_selection
end
end SignedWalk.Circle.Hull
