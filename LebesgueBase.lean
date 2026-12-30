module
public import StandardVol
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.MeasureTheory.Measure.Real

/-!
Ordinary product Lebesgue measure on the actual finite coordinate space.
This module is independent of the graph and of the choice of gauge.
-/
public section
noncomputable section
namespace SignedWalk.Euclid
open MeasureTheory Set
set_option autoImplicit false
set_option maxHeartbeats 2400000
abbrev Space (d : ℕ) := Fin d → ℝ
def vol {d : ℕ} (S : Set (Space d)) := volume.real S

theorem affine_image {d : ℕ} (a : Space d) (A : Matrix (Fin d) (Fin d) ℝ)
    (S : Set (Space d)) :
    vol ((fun z => a + A.mulVec z) '' S) = |A.det| * vol S := by
  let f := Matrix.toLin' A
  have eq : (fun z => a + A.mulVec z) '' S = (fun z => z + a) '' (f '' S) := by
    rw [Set.image_image]
    simp only [f,Matrix.toLin'_apply,add_comm a]
  rw [eq,vol,vol,measureReal_def,measureReal_def,Set.image_add_right,
    measure_preimage_add_right,Measure.addHaar_image_linearMap,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _),LinearMap.det_toLin']

def standard (n : ℕ) : Set (Space n) :=
  convexHull ℝ (insert 0 (Set.range fun i : Fin n => Pi.single i (1:ℝ)))

theorem compact_image {d : ℕ} (a : Space d) (A : Matrix (Fin d) (Fin d) ℝ) :
    IsCompact ((fun z => a + A.mulVec z) '' standard d) := by
  have h : IsCompact (standard d) :=
    ((Set.finite_range (fun i : Fin d => Pi.single i (1:ℝ))).insert 0).isCompact_convexHull ℝ
  exact h.image (continuous_const.add (Matrix.toLin' A).continuous_of_finiteDimensional)

theorem simplex_volume {d : ℕ} (a : Space d) (A : Matrix (Fin d) (Fin d) ℝ) :
    vol ((fun z => a + A.mulVec z) '' standard d) = |A.det| / (d.factorial : ℝ) := by
  rw [affine_image,vol,measureReal_def,standard,StandardVol.volume_hull,
      ENNReal.toReal_ofReal (by positivity)]
  ring

theorem lower_mono {d : ℕ} {S T : Set (Space d)} (h : S ⊆ T) (ht : IsCompact T) :
    vol S ≤ vol T := measureReal_mono h ht.measure_lt_top.ne

theorem glue {k : ℕ} {S T : Set (Space (k+2))} (hs : IsCompact S) (ht : IsCompact T)
    (a b : ℝ) (nz : a ≠ 0 ∨ b ≠ 0)
    (h : ∀ x ∈ S ∩ T, a*x 0 + b*x 1 = 0) : vol (S ∪ T) = vol S + vol T := by
  let f : Space (k+2) →ₗ[ℝ] ℝ := a • LinearMap.proj 0 + b • LinearMap.proj 1
  have fe (x : Space (k+2)) : f x = a*x 0 + b*x 1 := rfl
  have hf : LinearMap.ker f ≠ ⊤ := by
    intro e
    have z := LinearMap.ker_eq_top.mp e
    rcases nz with ha|hb
    · have ha' := fe (Pi.single 0 1)
      simp [z,Ne.symm ha] at ha'
    · have hb' := fe (Pi.single 1 1)
      simp [z,Ne.symm hb] at hb'
  have sub : S ∩ T ⊆ (LinearMap.ker f : Set (Space (k+2))) :=
    fun x hx => LinearMap.mem_ker.mpr ((fe x).trans (h x hx))
  have hd : AEDisjoint volume S T :=
    measure_mono_null sub (Measure.addHaar_submodule volume _ hf)
  exact measureReal_union₀ ht.nullMeasurableSet hd hs.measure_lt_top.ne ht.measure_lt_top.ne

#print axioms affine_image
#print axioms simplex_volume
#print axioms compact_image
#print axioms lower_mono
#print axioms glue
end SignedWalk.Euclid
end
