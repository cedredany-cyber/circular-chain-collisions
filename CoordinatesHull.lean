import Coordinates
import Mathlib.Analysis.Convex.Hull

namespace SignedWalk.Circle.Hull
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

def std (d : ℕ) : Set (Fin d → ℝ) := convexHull ℝ (stdPts d)

theorem spatial_convex (k : ℕ) (P : Vec → Prop) (S : Plane → Prop) :
    Convex ℝ (spatialSet k (full P S)) := by
  rintro _ ⟨p,v,hp,rfl⟩ _ ⟨q,w,hq,rfl⟩ a b a0 b0 ab
  exact ⟨_,_,.join hp hq b0 (by linarith),coord_mix k p q v w a b ab⟩

theorem spatial_full (k : ℕ) (P : Vec → Prop) (S : Plane → Prop) :
    spatialSet k (full P S) = convexHull ℝ (coordVertices k P S) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨p,v,h,rfl⟩
    induction h with
    | plane h => exact subset_convexHull ℝ _ (.inl ⟨_,h,rfl⟩)
    | pole h => exact subset_convexHull ℝ _ (.inr ⟨_,h,rfl⟩)
    | @join p q v w t _ _ h0 h1 a b =>
      rw [coord_mix k p q v w (1-t) t (by ring)]
      exact convex_convexHull ℝ _ a b (sub_nonneg.mpr h1) h0 (by ring)
  · apply convexHull_min _ (spatial_convex k P S)
    rintro _ (⟨p,h,rfl⟩|⟨v,h,rfl⟩)
    · exact ⟨_,_,.plane h,rfl⟩
    · exact ⟨_,_,.pole h,rfl⟩

theorem translate_convex {d : ℕ} (a : Fin d → ℝ) (A : _root_.Matrix (Fin d) (Fin d) ℝ)
    (S : Set (Fin d → ℝ)) :
    convexHull ℝ (translateMul a A '' S) = translateMul a A '' convexHull ℝ S := by
  apply Set.Subset.antisymm
  · apply convexHull_min (Set.image_mono (subset_convexHull ℝ S))
    rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩ x y x0 y0 h
    exact ⟨_,convex_convexHull ℝ _ hp hq x0 y0 h,translate_mix a A p q x y h⟩
  · have sub : convexHull ℝ S ⊆ translateMul a A ⁻¹' convexHull ℝ (translateMul a A '' S) := by
      apply convexHull_min
      · intro p hp
        exact subset_convexHull ℝ _ ⟨p,hp,rfl⟩
      intro p hp q hq x y x0 y0 h
      rw [Set.mem_preimage,translate_mix a A p q x y h]
      exact convex_convexHull ℝ _ hp hq x0 y0 h
    rintro _ ⟨p,hp,rfl⟩
    exact sub hp

theorem simplex_image (k : ℕ) (P : ℕ → Vec) (p q : Plane) :
    spatialSet k (simplexJoin (poleSet k P) p q) =
      (fun z => coord k noPoint (P 0) + (matrix (k+2) (joined k P p q)).mulVec z) ''
        std (k+2) := by
  rw [simplexJoin,spatial_full,vertices_image,affineJoined,translate_convex]
  rfl

#print axioms spatial_convex
#print axioms spatial_full
#print axioms translate_convex
#print axioms simplex_image
end
end SignedWalk.Circle.Hull
