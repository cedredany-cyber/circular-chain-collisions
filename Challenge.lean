module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.MetricSpace.Defs

/-!
# Reading collisions from noisy circular chains

Daniel Kanaan, Hexagon 2612.13061v1, Section 1. For a known, ordered list of
unsigned angles the hidden data are signs and a free isometric embedding.
Vertices are labelled. The task is recovery of every pair of coincident labels.
Angles are in radians. All angles, observations and comparisons are exact reals.
The final two statements relate this model to planar radial and chord bars.
-/

@[expose] public section
noncomputable section
namespace CircularChain
open scoped Real
set_option autoImplicit false

/-- Euclidean distance on pairs of reals, written out to avoid the product sup metric. -/
def length (p q : ℝ × ℝ) : ℝ := Real.sqrt ((p.1-q.1)^2 + (p.2-q.2)^2)

/-- An unknown isometric embedding of the whole Euclidean plane into the metric
observation space. Its origin is the centre of the circle. -/
abbrev Frame (X : Type) [MetricSpace X] :=
  { f : ℝ × ℝ → X // Function.Injective f ∧ ∀ p q, dist (f p) (f q) = length p q }

/-- Start on the positive horizontal axis of the unit circle. At step i rotate
by θ i if s i is true and by its negative otherwise. Only indices below m
affect the first m steps. -/
def unitPoint (θ : ℕ → ℝ) (s : ℕ → Bool) : ℕ → ℝ × ℝ
  | 0 => (1,0)
  | i+1 =>
    let p := unitPoint θ s i
    let a := Real.cos (θ i)
    let b := if s i then Real.sin (θ i) else -Real.sin (θ i)
    (a*p.1 - b*p.2, b*p.1 + a*p.2)

/-- The intrinsic position at radius R, before application of the frame. -/
def position (R : ℝ) (θ : ℕ → ℝ) (s : ℕ → Bool) (i : ℕ) : ℝ × ℝ :=
  (R*(unitPoint θ s i).1, R*(unitPoint θ s i).2)

/-- One decoder must work in every frame, for every sign word and all errors
of size at most ε at each label. The extra argument C is a noisy centre if
`centre` is true. Otherwise it is arbitrary and conveys no information.
This is identifiability only, without a finite precision requirement. -/
def Recover (X : Type) [MetricSpace X] (centre : Bool) (R : ℝ)
    (θ : ℕ → ℝ) (m : ℕ) (ε : ℝ) : Prop :=
  ∃ read : (Fin (m+1) → X) → X → Fin (m+1) → Fin (m+1) → Bool,
    ∀ (F : Frame X) (s : ℕ → Bool) (W : Fin (m+1) → X) (C : X),
      (∀ i, dist (F.val (position R θ s i.val)) (W i) ≤ ε) →
      (centre = true → dist (F.val (0,0)) C ≤ ε) →
      ∀ i j, read W C i j = true ↔
        F.val (position R θ s i.val) = F.val (position R θ s j.val)

/-- The starting point is pinned at (R,0). All radial bars have length R.
Each consecutive chord has the length for its unsigned angle at radius R. -/
def BarsFit (R : ℝ) (θ : ℕ → ℝ) (m : ℕ) (p : ℕ → ℝ × ℝ) : Prop :=
  p 0 = (R,0) ∧ (∀ i ≤ m, length (0,0) (p i) = R) ∧
  ∀ i < m, length (p i) (p (i+1)) =
    R * length (1,0) (Real.cos (θ i), Real.sin (θ i))

variable {X : Type} [MetricSpace X] {m : ℕ} {R ε : ℝ} {θ : ℕ → ℝ}

/-- Theorem 1. A common angle gives a sharp threshold including failure at
equality, with or without a noisy centre. F witnesses that frames exist. -/
theorem exact_threshold (F : Frame X) (centre : Bool) (hR : 0 < R)
    {a : ℝ} (ha : 0 < a) (hlt : a < π) (hm : 2 ≤ m) :
    Recover X centre R (fun _ ↦ a) m ε ↔ ε < R*Real.sin a/2 := by sorry

/-- Proposition 2, first criterion. The two possible chords skipping each
interior vertex differ by more than four times the error. -/
theorem variable_gap (X : Type) [MetricSpace X] (hR : 0 < R)
    (angles : ∀ i < m, 0 < θ i ∧ θ i < π)
    (gap : ∀ i, i+1 < m →
      4*ε < 2*R * Real.sin ((θ i + θ (i+1))/2) -
            2*R * Real.sin (|θ i - θ (i+1)|/2)) :
    Recover X false R θ m ε := by sorry

/-- Proposition 2, second criterion. Cumulative deviation from quarter turns
controls the tolerable noise independently of the signs. -/
theorem near_quarter (X : Type) [MetricSpace X] (hR : 0 < R)
    (angles : ∀ i < m, 0 < θ i ∧ θ i < π)
    (near : 2*ε/R + (∑ i ∈ Finset.range m, |θ i - π/2|) < 1) :
    Recover X false R θ m ε := by sorry

/-- The pinned radial and chord bar equations characterize exactly the
signed walks on the given circle, with possible repeated vertices. -/
theorem chain_iff (hR : 0 < R) (θ : ℕ → ℝ) (m : ℕ) (p : ℕ → ℝ × ℝ) :
    BarsFit R θ m p ↔ ∃ s : ℕ → Bool, ∀ i ≤ m, p i = position R θ s i := by sorry

/-- For nondegenerate angles an exact labelled chain fixes all signs used
to generate it in the chosen coordinates. -/
theorem chain_unique (hR : 0 < R) (angles : ∀ i < m, 0 < θ i ∧ θ i < π)
    (s t : ℕ → Bool) (same : ∀ i ≤ m, position R θ s i = position R θ t i) :
    ∀ i < m, s i = t i := by sorry

end CircularChain
end
