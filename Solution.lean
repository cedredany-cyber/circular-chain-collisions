module

public import VariableAngle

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


open SignedWalk.Circle
set_option maxHeartbeats 2400000

def metricGauge (X : Type) [MetricSpace X] : SignedWalk.Gauge X :=
  ⟨dist, dist_self, dist_comm, dist_triangle⟩

def placement (F : Frame X) : AngleScale.Placement (metricGauge X) :=
  ⟨F.val, F.property.1, F.property.2⟩

lemma walk_eq (z : State) (θ : ℕ → ℝ) (s : ℕ → Bool) (i : ℕ) :
    (SignedWalk.walk (spins z (fun k ↦ AngleScale.turn (θ k))) s i).val = unitPoint θ s i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [SignedWalk.walk, unitPoint]
    change (act (sense (AngleScale.turn (θ i)) (s i))
      (SignedWalk.walk (spins z (fun k ↦ AngleScale.turn (θ k))) s i)).val = _
    rw [← ih]
    cases h : s i <;> simp only [sense, Bool.false_eq_true, ite_false, ite_true,
      bar, act, AngleScale.turn]

lemma embed_eq (z : State) (R : ℝ) (θ : ℕ → ℝ) (s : ℕ → Bool) (i : ℕ) :
    Bars.embed R (SignedWalk.walk (spins z (fun k ↦ AngleScale.turn (θ k))) s i) =
      position R θ s i := by
  unfold Bars.embed
  rw [walk_eq]
  rfl

lemma loc_eq (F : AngleScale.Placement (metricGauge X)) (R a : ℝ) (s : ℕ → Bool) (i : ℕ) :
    AngleScale.loc F R (AngleScale.turn a) s i = F.f (position R (fun _ ↦ a) s i) :=
  congrArg F.f (embed_eq (AngleScale.turn a) R (fun _ ↦ a) s i)

lemma centered_eq (R : ℝ) (θ : ℕ → ℝ) (s : ℕ → Bool) (i : ℕ) :
    Bars.embed R (act start (SignedWalk.walk (spins J (fun k ↦ AngleScale.turn (θ k))) s i)) =
      position R θ s i := by
  rw [show ∀ x, act start x = x from fun x ↦ by
    apply Subtype.ext
    simp [act, start]]
  exact embed_eq _ _ _ _ _

lemma from_cut (X : Type) [MetricSpace X] (hR : 0 < R)
    (angles : ∀ i < m, 0 < θ i ∧ θ i < π) {r : ℕ → ℝ}
    (cut : VariableAngle.Separates R ε θ r m) : Recover X false R θ m ε := by
  refine ⟨fun W _ i j ↦ VariableAngle.read (metricGauge X) θ r W i j, ?_⟩
  intro F s W C noisy _ i j
  have points (k : ℕ) :
      VariableAngle.point (placement F) R θ s k = F.val (position R θ s k) :=
    congrArg F.val (embed_eq J R θ s k)
  have obs : VariableAngle.Observed (placement F) R θ s W ε := by
    intro k
    rw [points]
    exact noisy k
  rw [VariableAngle.read_correct hR angles cut obs, points, points]

/-- Theorem 1. A common angle gives a sharp threshold including failure at
equality, with or without a noisy centre. F witnesses that frames exist. -/
theorem exact_threshold (F : Frame X) (centre : Bool) (hR : 0 < R)
    {a : ℝ} (ha : 0 < a) (hlt : a < π) (hm : 2 ≤ m) :
    Recover X centre R (fun _ ↦ a) m ε ↔ ε < R*Real.sin a/2 := by
  refine Iff.trans ?_ (AngleScale.exact_threshold (placement F) centre hR ha hlt hm)
  constructor
  · rintro ⟨read, good⟩
    refine ⟨read, ?_⟩
    intro G s W C noisy cen i j
    simp only [loc_eq] at noisy ⊢
    exact good ⟨G.f, G.inj, G.iso⟩ s W C noisy cen i j
  · rintro ⟨read, good⟩
    refine ⟨read, ?_⟩
    intro G s W C noisy cen i j
    have answer := good (placement G) s W C
    simp only [loc_eq] at answer
    exact answer noisy cen i j

/-- Proposition 2, first criterion. The two possible chords skipping each
interior vertex differ by more than four times the error. -/
theorem variable_gap (X : Type) [MetricSpace X] (hR : 0 < R)
    (angles : ∀ i < m, 0 < θ i ∧ θ i < π)
    (gap : ∀ i, i+1 < m →
      4*ε < 2*R * Real.sin ((θ i + θ (i+1))/2) -
            2*R * Real.sin (|θ i - θ (i+1)|/2)) :
    Recover X false R θ m ε := by
  exact from_cut X hR angles (VariableAngle.middle_separates gap)

/-- Proposition 2, second criterion. Cumulative deviation from quarter turns
controls the tolerable noise independently of the signs. -/
theorem near_quarter (X : Type) [MetricSpace X] (hR : 0 < R)
    (angles : ∀ i < m, 0 < θ i ∧ θ i < π)
    (near : 2*ε/R + (∑ i ∈ Finset.range m, |θ i - π/2|) < 1) :
    Recover X false R θ m ε := by
  exact from_cut X hR angles (VariableAngle.radius_separates hR near)

/-- The pinned radial and chord bar equations characterize exactly the
signed walks on the given circle, with possible repeated vertices. -/
theorem chain_iff (hR : 0 < R) (θ : ℕ → ℝ) (m : ℕ) (p : ℕ → ℝ × ℝ) :
    BarsFit R θ m p ↔ ∃ s : ℕ → Bool, ∀ i ≤ m, p i = position R θ s i := by
  have h := Bars.chain_iff hR start (fun k ↦ AngleScale.turn (θ k)) m p
  simp only [centered_eq] at h
  have h0 : Bars.embed R start = (R,0) := by simp [Bars.embed, Bars.scale, start]
  unfold Bars.Chain at h
  rw [h0] at h
  exact h

/-- For nondegenerate angles an exact labelled chain fixes all signs used
to generate it in the chosen coordinates. -/
theorem chain_unique (hR : 0 < R) (angles : ∀ i < m, 0 < θ i ∧ θ i < π)
    (s t : ℕ → Bool) (same : ∀ i ≤ m, position R θ s i = position R θ t i) :
    ∀ i < m, s i = t i := by
  apply Bars.chain_unique hR start (fun k ↦ AngleScale.turn (θ k)) m _ s t
  · simpa only [centered_eq] using same
  · exact fun i hi ↦ (Real.sin_pos_of_pos_of_lt_pi (angles i hi).1 (angles i hi).2).ne'

end CircularChain
end
