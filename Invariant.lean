import Physical
import DirectOrientation
import CoordinatesHull
import LebesgueBase

namespace SignedWalk.Circle.Direct
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open Radix
variable {k : ℕ} {s : ℝ} {f : Space k → Space k}

/-- The order on polar coordinates agrees with the determinant convention. -/
def fromCoords (z : Fin (k+2) → ℝ) : Space k :=
  ((z 0, z 1), fun i => z ⟨k-1-i.val+2,by omega⟩)

theorem coords_left (x : Space k) : fromCoords (Physical.coords x) = x := by
  apply Prod.ext
  · rfl
  · funext i
    change Hull.coordAt k x.1 (Physical.extend x.2) (k-1-i.val+2) = x.2 i
    rw [Hull.coordAt,show k-1-(k-1-i.val)=i.val by omega]
    simp [Physical.extend,i.isLt]

theorem coords_right (z : Fin (k+2) → ℝ) : Physical.coords (fromCoords z) = z := by
  ext ⟨i,hi⟩
  rcases i with _|_|i
  · rfl
  · rfl
  · change Physical.extend (fromCoords z).2 (k-1-i) = z ⟨i+2,hi⟩
    rw [Physical.extend,dite_eq_left (by omega)]
    change z ⟨k-1-(k-1-i)+2,_⟩ = z ⟨i+2,hi⟩
    congr 1
    exact Fin.ext (by dsimp;omega)

def coordEquiv (k : ℕ) : Space k ≃ₗ[ℝ] (Fin (k+2) → ℝ) where
  toFun := Physical.coords
  invFun := fromCoords
  left_inv := coords_left
  right_inv := coords_right
  map_add' x y := by
    ext ⟨i,hi⟩
    rcases i with _|_|i
    · rfl
    · rfl
    · simp [Physical.coords,Hull.coord,Hull.coordAt,Physical.extend,
        show k-1-i < k by omega]
  map_smul' t x := by
    ext ⟨i,hi⟩
    rcases i with _|_|i
    · rfl
    · rfl
    · simp [Physical.coords,Hull.coord,Hull.coordAt,Physical.extend,
        show k-1-i < k by omega]

theorem in_coordinates (h : Signed s f) :
    ∃ A : Matrix (Fin (k+2)) (Fin (k+2)) ℝ, A.det = s ∧
      ∀ x, Physical.coords (f x) = Physical.coords (f 0) + A.mulVec (Physical.coords x) := by
  obtain ⟨L,det,act⟩ := h.linear
  let e := coordEquiv k
  let M := e.toLinearMap.comp (L.comp e.symm.toLinearMap)
  refine ⟨LinearMap.toMatrix' M,?_,?_⟩
  · rw [LinearMap.det_toMatrix']
    exact (LinearMap.det_conj L e).trans det
  · intro x
    change e (f x) = e (f 0) + (LinearMap.toMatrix' M).mulVec (e x)
    rw [act x,map_add,add_comm (e (L x)),LinearMap.toMatrix'_mulVec]
    change e (f 0) + e (L x) = e (f 0) + e (L (e.symm (e x)))
    rw [e.symm_apply_apply]

theorem convex_image (S : Set (Space k)) (h : Signed s f) :
    ∃ A : Matrix (Fin (k+2)) (Fin (k+2)) ℝ, A.det=s ∧
      convexHull ℝ (Physical.coords '' (f '' S)) =
        (fun z => Physical.coords (f 0) + A.mulVec z) '' convexHull ℝ (Physical.coords '' S) := by
  obtain ⟨A,det,act⟩ := in_coordinates h
  have eq : Physical.coords '' (f '' S) =
      Hull.translateMul (Physical.coords (f 0)) A '' (Physical.coords '' S) := by
    rw [Set.image_image,Set.image_image]
    exact congrArg (fun g => g '' S) (funext act)
  refine ⟨A,det,?_⟩
  rw [eq,Hull.translate_convex]
  rfl

theorem volume_image (S : Set (Space k)) (h : Signed s f) :
    Euclid.vol (convexHull ℝ (Physical.coords '' (f '' S))) =
      Euclid.vol (convexHull ℝ (Physical.coords '' S)) := by
  obtain ⟨A,det,eq⟩ := convex_image S h
  rw [eq,Euclid.affine_image,det]
  rcases h.sign with rfl|rfl <;> simp


/-- The companion result uses the full extended-valued measure, so an
infinite-volume hull is included without any finiteness hypothesis. -/
theorem volume_image_full (S : Set (Space k)) (h : Signed s f) :
    MeasureTheory.volume (convexHull ℝ (Physical.coords '' (f '' S))) =
      MeasureTheory.volume (convexHull ℝ (Physical.coords '' S)) := by
  obtain ⟨A,det,eq⟩ := convex_image S h
  let L := Matrix.toLin' A
  let a := Physical.coords (f 0)
  let T := convexHull ℝ (Physical.coords '' S)
  have change_image : (fun z => a + A.mulVec z) '' T = (fun z => z + a) '' (L '' T) := by
    rw [Set.image_image]
    simp only [L,Matrix.toLin'_apply,add_comm a]
  rw [eq,change_image,Set.image_add_right,MeasureTheory.measure_preimage_add_right,
    MeasureTheory.Measure.addHaar_image_linearMap,LinearMap.det_toLin',det]
  rcases h.sign with rfl|rfl <;> simp [T]

#print axioms volume_image_full
#print axioms coordEquiv
#print axioms in_coordinates
#print axioms convex_image
#print axioms volume_image
end
end SignedWalk.Circle.Direct
