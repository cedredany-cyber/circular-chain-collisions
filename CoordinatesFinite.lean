import CoordinatesHull
import CoordinatesDet

/-!
Finite generating sets in actual coordinates. No affine independence
or general-position assumption enters the coordinate identifications.
The tail lemmas apply to the concrete zero-padded pole coordinates.
-/
namespace SignedWalk.Circle.Hull
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

def simplexVertices (k : ℕ) (P : ℕ → Vec) (p q : Plane) :
    Finset (Fin (k+2) → ℝ) :=
  ((stdPts_finite (k+2)).image (affineJoined k P p q)).toFinset

theorem simplexVertices_coe (k : ℕ) (P : ℕ → Vec) (p q : Plane) :
    (simplexVertices k P p q : Set (Fin (k+2) → ℝ)) =
      coordVertices k (poleSet k P) (fun z => z=p ∨ z=q) := by
  rw [simplexVertices,Set.Finite.coe_toFinset,vertices_image]

theorem simplex_hull (k : ℕ) (P : ℕ → Vec) (p q : Plane) :
    spatialSet k (simplexJoin (poleSet k P) p q) =
      convexHull ℝ (simplexVertices k P p q : Set (Fin (k+2) → ℝ)) := by
  rw [simplexJoin,spatial_full,simplexVertices_coe]

theorem pole_finite (k : ℕ) (P : ℕ → Vec) : Set.Finite {v | poleSet k P v} := by
  have e : {v | poleSet k P v} = P '' {i | i ≤ k} := by
    ext x; exact exists_congr fun i => and_congr_right (fun _ => eq_comm)
  rw [e]
  exact (Set.finite_Iic k).image _

theorem coordVertices_finite (k : ℕ) {P : Vec → Prop} {S : Plane → Prop}
    (fp : Set.Finite {v | P v}) (fs : Set.Finite {x | S x}) :
    (coordVertices k P S).Finite :=
  (fs.image (fun p => coord k p noVec)).union (fp.image (coord k noPoint))

def Supported (k : ℕ) (v : Vec) : Prop := ∀ j, k ≤ j → v j=0

theorem actual_supported (k : ℕ) (ω : State) (v : Vec) (h : poleSet k (actual ω k) v) :
    Supported k v := by
  obtain ⟨i,hi,rfl⟩ := h
  intro j hj
  simp [actual,truncate,not_lt.mpr hj]

theorem dilate_supported (k : ℕ) (Q : ℝ) (ω : State) (v : Vec)
    (h : poleSet k (dilate Q (actual ω k)) v) : Supported k v := by
  obtain ⟨i,hi,rfl⟩ := h
  intro j hj
  simp [dilate,contractV,actual,truncate,not_lt.mpr hj]

theorem full_supported {k : ℕ} {P : Vec → Prop} {S : Plane → Prop}
    (supp : ∀ v, P v → Supported k v) {p : Plane} {v : Vec} (h : full P S p v) :
    Supported k v := by
  induction h with
  | plane _ => exact fun _ _ => rfl
  | pole hv => exact supp _ hv
  | join _ _ _ _ a b => intro j hj; simp [vmix,a j hj,b j hj]

theorem same_vector {k : ℕ} {p q : Plane} {v w : Vec}
    (suppv : Supported k v) (suppw : Supported k w) (h : coord k p v = coord k q w) :
    v = w := by
  funext j
  by_cases hj : k ≤ j
  · rw [suppv j hj,suppw j hj]
  · have key := congrFun h ⟨k-1-j+2,by omega⟩
    change v (k-1-(k-1-j)) = w (k-1-(k-1-j)) at key
    rwa [show k-1-(k-1-j)=j by omega] at key

theorem spatial_inter {k : ℕ} {T U : Plane → Vec → Prop}
    (a : ∀ p v, T p v → Supported k v) (b : ∀ p v, U p v → Supported k v) :
    spatialSet k T ∩ spatialSet k U = spatialSet k (fun p v => T p v ∧ U p v) := by
  ext x
  constructor
  · rintro ⟨⟨p,v,hp,rfl⟩,⟨q,w,hq,e⟩⟩
    have ep := same_point e
    have ev := same_vector (b _ _ hq) (a _ _ hp) e
    subst q w
    exact ⟨p,v,⟨hp,hq⟩,rfl⟩
  · rintro ⟨p,v,⟨hp,hq⟩,rfl⟩
    exact ⟨⟨p,v,hp,rfl⟩,⟨p,v,hq,rfl⟩⟩

/-- Dilation of a joined simplex before projecting to d coordinates. -/
theorem simplex_scale (Q : ℝ) (k : ℕ) (P : ℕ → Vec) (p q : Plane) :
    spatialSet k (simplexJoin (poleSet k (dilate Q P)) (contract Q p) (contract Q q)) =
      (fun z : Fin (k+2) → ℝ => Q • z) '' spatialSet k (simplexJoin (poleSet k P) p q) := by
  have e : image Q (fun x => x=p ∨ x=q) =
      fun x => x=contract Q p ∨ x=contract Q q := by
    funext x
    apply propext
    constructor
    · rintro ⟨y,h|h,rfl⟩
      · exact .inl (congrArg (contract Q) h)
      · exact .inr (congrArg (contract Q) h)
    · rintro (rfl|rfl)
      · exact ⟨p,.inl rfl,rfl⟩
      · exact ⟨q,.inr rfl,rfl⟩
  unfold simplexJoin
  rw [← e]
  ext z
  constructor
  · rintro ⟨x,v,h,rfl⟩
    obtain ⟨y,w,g,rfl,rfl⟩ := (scaled_full Q k _ _ _ _).mp h
    exact ⟨_,⟨y,w,g,rfl⟩,(coord_scale k y w Q).symm⟩
  · rintro ⟨_,⟨p,v,h,rfl⟩,rfl⟩
    exact ⟨_,_,(scaled_full Q k _ _ _ _).mpr ⟨p,v,h,rfl,rfl⟩,coord_scale k p v Q⟩

#print axioms simplex_hull
#print axioms pole_finite
#print axioms coordVertices_finite
#print axioms spatial_inter
#print axioms same_vector
#print axioms simplex_scale
end
end SignedWalk.Circle.Hull
