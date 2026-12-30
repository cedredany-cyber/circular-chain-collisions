import CoordinatesFinite
namespace SignedWalk.Circle.Hull
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

/-- A single projected, dilated sector. -/
def piece (k : ℕ) (Q : ℝ) (P : Vec → Prop) (p q : Plane) :=
  spatialSet k (fun x y => ∃ a b, simplexJoin P p q a b ∧ x=contract Q a ∧ y=contractV Q b)

theorem piece_simplex (k : ℕ) (Q : ℝ) (P : ℕ → Vec) (p q : Plane) :
    piece k Q (poleSet k P) p q =
      spatialSet k (simplexJoin (poleSet k (dilate Q P)) (contract Q p) (contract Q q)) := by
  rw [simplex_scale]
  ext z
  constructor
  · rintro ⟨_,_,⟨a,b,h,rfl,rfl⟩,rfl⟩
    exact ⟨_,⟨a,b,h,rfl⟩,(coord_scale k a b Q).symm⟩
  · rintro ⟨_,⟨a,b,h,rfl⟩,rfl⟩
    exact ⟨_,_,⟨a,b,h,rfl,rfl⟩,coord_scale k a b Q⟩

theorem piece_image (k : ℕ) (Q : ℝ) (P : ℕ → Vec) (p q : Plane) :
    piece k Q (poleSet k P) p q =
      (fun z => coord k noPoint (dilate Q P 0) +
        (matrix (k+2) (joined k (dilate Q P) (contract Q p) (contract Q q))).mulVec z) ''
          std (k+2) := by
  rw [piece_simplex,simplex_image]

def halfPieces (k : ℕ) (Q : ℝ) (P : Vec → Prop) (L R s v K : ℝ) :=
  piece k Q P (-L,0) (v,s*K) ∪ piece k Q P (R,0) (v,s*K)

theorem blocks_union (k : ℕ) (Q : ℝ) (P : Vec → Prop) (L R s v K : ℝ) :
    spatialSet k (scaledBlocks Q P L R s v K) =
      halfPieces k Q P L R s 0 c ∪ halfPieces k Q P L R (-s) v K := by
  ext z
  constructor
  · rintro ⟨_,_,⟨a,b,h,rfl,rfl⟩,rfl⟩
    rcases h with (h|h)|(h|h)
    · exact .inl (.inl ⟨_,_,⟨a,b,h,rfl,rfl⟩,rfl⟩)
    · exact .inl (.inr ⟨_,_,⟨a,b,h,rfl,rfl⟩,rfl⟩)
    · exact .inr (.inl ⟨_,_,⟨a,b,h,rfl,rfl⟩,rfl⟩)
    · exact .inr (.inr ⟨_,_,⟨a,b,h,rfl,rfl⟩,rfl⟩)
  · rintro ((h|h)|(h|h)) <;> obtain ⟨_,_,⟨a,b,t,rfl,rfl⟩,rfl⟩ := h
    · exact ⟨_,_,⟨a,b,.inl (.inl t),rfl,rfl⟩,rfl⟩
    · exact ⟨_,_,⟨a,b,.inl (.inr t),rfl,rfl⟩,rfl⟩
    · exact ⟨_,_,⟨a,b,.inr (.inl t),rfl,rfl⟩,rfl⟩
    · exact ⟨_,_,⟨a,b,.inr (.inr t),rfl,rfl⟩,rfl⟩

variable {k : ℕ} {Q L R s v K : ℝ} {P : Vec → Prop}

theorem piece_left (zero : vHull P noVec) (pos : 0 ≤ Q)
    (l : 0 < L) (sg : s=1 ∨ s= -1) (ht : 0 < K)
    (z : Fin (k+2) → ℝ) (h : z ∈ piece k Q P (-L,0) (v,s*K)) :
    0 ≤ s*z 1 ∧ K*z 0 ≤ v*(s*z 1) := by
  obtain ⟨_,_,⟨a,b,e,rfl,rfl⟩,rfl⟩ := h
  have join : Join P (Triangle L 0 v K s) a b := by
    rw [sector_simplex sg (by linarith) ht (.inr rfl) zero,zero_sub]
    exact e
  have t := projected join l.le le_rfl ht.le
  rw [coord_zero,coord_one]
  dsimp only [contract]
  exact ⟨by linarith only [mul_nonneg pos t.1],
    by linarith only [mul_le_mul_of_nonneg_left t.2.2.2 pos]⟩

theorem piece_right (zero : vHull P noVec) (pos : 0 ≤ Q)
    (r : 0 < R) (sg : s=1 ∨ s= -1) (ht : 0 < K)
    (z : Fin (k+2) → ℝ) (h : z ∈ piece k Q P (R,0) (v,s*K)) :
    0 ≤ s*z 1 ∧ v*(s*z 1) ≤ K*z 0 := by
  obtain ⟨_,_,⟨a,b,e,rfl,rfl⟩,rfl⟩ := h
  have join : Join P (Triangle 0 R v K s) a b := by
    rw [sector_simplex sg (by linarith) ht (.inl rfl) zero,sub_zero]
    exact e
  have t := projected join le_rfl r.le ht.le
  rw [coord_zero,coord_one]
  dsimp only [contract]
  exact ⟨by linarith only [mul_nonneg pos t.1],
    by linarith only [mul_le_mul_of_nonneg_left t.2.2.1 pos]⟩

theorem piece_overlap (zero : vHull P noVec) (pos : 0 ≤ Q)
    (l : 0 < L) (r : 0 < R) (sg : s=1 ∨ s= -1) (ht : 0 < K) (v : ℝ)
    (z : Fin (k+2) → ℝ)
    (h : z ∈ piece k Q P (-L,0) (v,s*K) ∩ piece k Q P (R,0) (v,s*K)) :
    K*z 0 + (-(v*s))*z 1 = 0 := by
  linarith only [(piece_left zero pos l sg ht z h.1).2,(piece_right zero pos r sg ht z h.2).2]

theorem halfPieces_sign (zero : vHull P noVec) (pos : 0 ≤ Q)
    (l : 0 < L) (r : 0 < R) (sg : s=1 ∨ s= -1) (ht : 0 < K)
    (z : Fin (k+2) → ℝ) (h : z ∈ halfPieces k Q P L R s v K) : 0 ≤ s*z 1 := by
  rcases h with a|a
  · exact (piece_left zero pos l sg ht z a).1
  · exact (piece_right zero pos r sg ht z a).1

theorem halves_overlap (zero : vHull P noVec) (pos : 0 ≤ Q)
    (l : 0 < L) (r : 0 < R) (sg : s=1 ∨ s= -1) (ht : 0 < K) (v : ℝ)
    (z : Fin (k+2) → ℝ)
    (h : z ∈ halfPieces k Q P L R s 0 c ∩ halfPieces k Q P L R (-s) v K) :
    0*z 0 + 1*z 1 = 0 := by
  have neg : -s=1 ∨ -s= -1 := by rcases sg with rfl|rfl <;> simp
  have a := halfPieces_sign zero pos l r sg (by norm_num [c]) z h.1
  have b := halfPieces_sign zero pos l r neg ht z h.2
  rcases sg with rfl|rfl <;> linarith only [a,b]

#print axioms piece_simplex
#print axioms piece_image
#print axioms blocks_union
#print axioms piece_overlap
#print axioms halves_overlap
end
end SignedWalk.Circle.Hull
