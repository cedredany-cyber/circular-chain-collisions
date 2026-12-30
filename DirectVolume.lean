/-
Lebesgue volume of convex hulls is unchanged by the direct normalizer.
-/
import DirectQuotient
import Physical
import LebesgueBase

namespace SignedWalk.Circle.Direct
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
open MeasureTheory Radix
variable {k : ℕ}

def toCoords : Space k →ₗ[ℝ] (Fin (k+2) → ℝ) where
  toFun := Physical.coords
  map_add' x y := by
    funext i
    obtain ⟨i,hi⟩ := i
    rcases i with _|_|i
    · rfl
    · rfl
    · simp [Physical.coords,Hull.coord,Hull.coordAt,Physical.extend,
        show k-1-i<k by omega]
  map_smul' a x := by
    funext i
    obtain ⟨i,hi⟩ := i
    rcases i with _|_|i
    · rfl
    · rfl
    · simp [Physical.coords,Hull.coord,Hull.coordAt,Physical.extend,
        show k-1-i<k by omega]

lemma coord_inj : Function.Injective (toCoords (k:=k)) := by
  intro x y he
  apply Prod.ext
  · exact Hull.same_point he
  · funext i
    have hh := congrFun he (⟨k-1-i.val+2,by omega⟩ : Fin (k+2))
    simp [toCoords,Physical.coords,Hull.coord,Hull.coordAt,Physical.extend,
      show k-1-(k-1-i.val)=i.val by omega] at hh
    exact hh

lemma coord_surj : Function.Surjective (toCoords (k:=k)) := by
  intro y
  let z := fun i : Fin k => y ⟨k-1-i.val+2,by omega⟩
  refine ⟨((y 0,y 1),z),?_⟩
  funext i
  obtain ⟨i,hi⟩ := i
  rcases i with _|_|i
  · rfl
  · rfl
  · simp [toCoords,Physical.coords,Hull.coord,Hull.coordAt,Physical.extend,z,
      show k-1-i < k by omega,show k-1-(k-1-i)=i by omega]

def flat : Space k ≃ₗ[ℝ] (Fin (k+2) → ℝ) :=
  LinearEquiv.ofBijective toCoords ⟨coord_inj,coord_surj⟩

lemma hull_affine {E : Type} [AddCommGroup E] [Module ℝ E]
    (L : E →ₗ[ℝ] E) (v : E) (U : Set E) :
    convexHull ℝ ((fun z => L z+v) '' U) = (fun z => z+v) '' (L '' (convexHull ℝ U)) := by
  let g : E → E := fun z => L z+v
  have hg (x y : E) (a b : ℝ) (h : a+b=1) :
      g (a • x + b • y) = a • g x + b • g y := by
    dsimp [g]
    rw [map_add,map_smul,map_smul,smul_add,smul_add,add_add_add_comm (a • L x),
      ← add_smul,h,one_smul]
  rw [Set.image_image]
  change convexHull ℝ (g '' U) = g '' convexHull ℝ U
  apply Set.Subset.antisymm
  · apply convexHull_min (Set.image_mono (subset_convexHull ℝ U))
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ a b ha hb hab
    exact ⟨_,convex_convexHull ℝ U hx hy ha hb hab,hg x y a b hab⟩
  · refine Set.image_subset_iff.mpr (convexHull_min ?_ ?_)
    · exact fun x hx => subset_convexHull ℝ _ ⟨x,hx,rfl⟩
    · intro x hx y hy a b ha hb hab
      change g (a • x + b • y) ∈ convexHull ℝ (g '' U)
      rw [hg _ _ _ _ hab]
      exact convex_convexHull ℝ _ hx hy ha hb hab

theorem volume_invariant (f : Space k → Space k) (hf : Signed 1 f) (S : Set (Space k)) :
    volume (convexHull ℝ (Physical.coords '' (f '' S))) =
    volume (convexHull ℝ (Physical.coords '' S)) := by
  obtain ⟨L,hL,hf⟩ := hf.linear
  let e : Space k ≃ₗ[ℝ] (Fin (k+2) → ℝ) := flat
  let M := e.toLinearMap.comp (L.comp e.symm.toLinearMap)
  have hm : LinearMap.det M = 1 := (LinearMap.det_conj L e).trans hL
  have he : Physical.coords '' (f '' S) =
      (fun z => M z+e (f 0)) '' (Physical.coords '' S) := by
    change e '' (f '' S) = (fun z => M z+e (f 0)) '' (e '' S)
    rw [Set.image_image,Set.image_image]
    apply congrArg (fun g => g '' S)
    funext x
    dsimp only [M,LinearMap.comp_apply,LinearEquiv.coe_coe]
    rw [hf x,map_add,e.symm_apply_apply]
  rw [he,hull_affine,Set.image_add_right,measure_preimage_add_right,
    Measure.addHaar_image_linearMap,hm,abs_one,ENNReal.ofReal_one,one_mul]

#print axioms volume_invariant
end
end SignedWalk.Circle.Direct
