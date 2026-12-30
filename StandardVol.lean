module
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Convex.Combination

/-!
Lebesgue measure of the full-dimensional coordinate simplex.

The proof splits off one coordinate at a time by a measure-preserving
equivalence. It uses no Euclidean simplex volume formula. The degree-zero
case takes the product over the empty index set, with total mass one.
-/

public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace SignedWalk.StandardVol

/-- Coordinate simplex, including all of its boundary. -/
def simplex (n : ℕ) (t : ℝ) : Set (Fin n → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ t}

theorem simplex_closed (n : ℕ) (t : ℝ) : IsClosed (simplex n t) := by
  have hn : IsClosed {x : Fin n → ℝ | ∀ i, 0 ≤ x i} := by
    rw [ofPred_forall]
    exact isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)
  exact hn.inter (isClosed_le (continuous_finsetSum _ fun i _ ↦ continuous_apply i)
    continuous_const)

/-- Inserting the first coordinate in a tuple recovers the successor dimension. -/
def join (n : ℕ) : (ℝ × (Fin n → ℝ)) ≃ᵐ (Fin (n+1) → ℝ) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) ↦ ℝ) 0).symm

lemma join_apply (n : ℕ) (u : ℝ) (x : Fin n → ℝ) :
    join n (u,x) = Fin.cons u x := by
  simp only [join, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
    Equiv.coe_fn_mk, Fin.insertNth_zero,cast_eq]

lemma join_preserving (n : ℕ) :
    MeasurePreserving (join n) (volume.prod volume) volume :=
  (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) ↦ ℝ) 0).symm _

lemma fibre (n : ℕ) (u t : ℝ) (x : Fin n → ℝ) :
    join n (u,x) ∈ simplex (n+1) t ↔ u ∈ Icc 0 t ∧ x ∈ simplex n (t-u) := by
  rw [join_apply]
  simp only [simplex, mem_ofPred_eq, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ,
    Fin.sum_univ_succ, mem_Icc]
  constructor
  · rintro ⟨⟨hu,hx⟩,hs⟩
    exact ⟨⟨hu,(le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ hx i)).trans hs⟩,
      hx, le_sub_iff_add_le'.mpr hs⟩
  · rintro ⟨⟨hu,_⟩,hx,hs⟩
    exact ⟨⟨hu,hx⟩,le_sub_iff_add_le'.mp hs⟩

/-- Tonelli with exact closed sections, including the endpoint t. -/
theorem slices (n : ℕ) (t : ℝ) :
    volume (simplex (n+1) t) = ∫⁻ u in Icc (0:ℝ) t, volume (simplex n (t-u)) := by
  rw [← (join_preserving n).measure_preimage_equiv,
    Measure.prod_apply ((join n).measurable (simplex_closed (n+1) t).measurableSet),
    ← lintegral_indicator measurableSet_Icc]
  apply lintegral_congr
  intro u
  by_cases hu : u ∈ Icc 0 t
  · rw [indicator_of_mem hu]
    congr 1
    ext x
    exact (fibre n u t x).trans (and_iff_right hu)
  · rw [indicator_of_notMem hu]
    have hempty : Prod.mk u ⁻¹' (join n ⁻¹' simplex (n+1) t) = ∅ := by
      ext x
      exact (fibre n u t x).trans (iff_of_false (fun h ↦ hu h.1) (notMem_empty _))
    rw [hempty, measure_empty]

lemma integrate (n : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    (∫⁻ u in Icc (0:ℝ) t, ENNReal.ofReal ((t-u)^n / (n.factorial:ℝ))) =
      ENNReal.ofReal (t^(n+1) / ((n+1).factorial:ℝ)) := by
  have hc : Continuous (fun u : ℝ ↦ (t-u)^n / (n.factorial:ℝ)) :=
    ((continuous_const.sub continuous_id').pow n).div_const _
  have hn : 0 ≤ᵐ[volume.restrict (Icc 0 t)] (fun u : ℝ ↦ (t-u)^n / (n.factorial:ℝ)) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
    exact div_nonneg (pow_nonneg (sub_nonneg.mpr hu.2) _) (Nat.cast_nonneg _)
  rw [← ofReal_integral_eq_lintegral_ofReal hc.integrableOn_Icc hn,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht,
    intervalIntegral.integral_div, intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u^n),
    sub_self, sub_zero, integral_pow, zero_pow (Nat.succ_ne_zero n), sub_zero,
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, div_mul_eq_div_div]

/-- Measure for any dimension and nonnegative intercept. -/
theorem volume_dilate (n : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    volume (simplex n t) = ENNReal.ofReal (t^n / (n.factorial:ℝ)) := by
  induction n generalizing t with
  | zero =>
    have hu : simplex 0 t = univ := by
      ext x
      simp [simplex, ht]
    rw [hu, volume_pi, Measure.pi_empty_univ]
    simp
  | succ n ih =>
    rw [slices, ← integrate n t ht]
    exact setLIntegral_congr_fun measurableSet_Icc (fun u hu ↦ ih (t-u) (sub_nonneg.mpr hu.2))

theorem volume_simplex (n : ℕ) :
    volume {x : Fin n → ℝ | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1} =
      ENNReal.ofReal (1 / (n.factorial:ℝ)) := by
  simpa only [one_pow, simplex] using volume_dilate n 1 zero_le_one

theorem convex_simplex (n : ℕ) (t : ℝ) : Convex ℝ (simplex n t) := by
  rintro x ⟨hx,hxs⟩ y ⟨hy,hys⟩ a b ha hb hab
  refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hb (hy i)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  exact (add_le_add (mul_le_mul_of_nonneg_left hxs ha) (mul_le_mul_of_nonneg_left hys hb)).trans
    (by rw [← add_mul, hab, one_mul])

/-- Barycentric coordinates with the slack variable at the origin. -/
theorem hull_eq_simplex (n : ℕ) :
    convexHull ℝ (insert (0 : Fin n → ℝ) (range fun i : Fin n ↦ Pi.single i (1 : ℝ))) =
      simplex n 1 := by
  apply Subset.antisymm
  · apply convexHull_min _ (convex_simplex n 1)
    rintro x (rfl | ⟨i,rfl⟩)
    · simp [simplex]
    · refine ⟨fun j ↦ ?_, ?_⟩
      · simp only [Pi.single_apply]
        split <;> simp
      · simp [Pi.single_apply]
  · rintro x ⟨hx,hs⟩
    let w : Fin (n+1) → ℝ := Fin.cons (1 - ∑ i, x i) x
    let p : Fin (n+1) → Fin n → ℝ := Fin.cons 0 (fun i ↦ Pi.single i 1)
    apply mem_convexHull_of_exists_fintype w p
    · simpa only [w, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ] using
        And.intro (sub_nonneg.mpr hs) hx
    · rw [Fin.sum_univ_succ]
      simp [w]
    · rw [Fin.forall_fin_succ]
      exact ⟨mem_insert _ _, fun i ↦ mem_insert_of_mem _ (mem_range_self i)⟩
    · rw [Fin.sum_univ_succ]
      ext j
      simp [w, p, Finset.sum_apply, Pi.single_apply]

theorem volume_hull (n : ℕ) :
    volume (convexHull ℝ (insert (0 : Fin n → ℝ) (range fun i : Fin n ↦ Pi.single i (1 : ℝ)))) =
      ENNReal.ofReal (1 / (n.factorial:ℝ)) := by
  rw [hull_eq_simplex]
  exact volume_simplex n

#print axioms volume_dilate
#print axioms volume_simplex
#print axioms hull_eq_simplex
#print axioms volume_hull

end SignedWalk.StandardVol

