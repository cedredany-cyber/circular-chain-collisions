import VariableChord

/-!
Known unsigned angles in (0,π), with hidden signs. The decoder compares
the observed chord skipping a vertex to a threshold specific to that pair,
then replays the known rotations. Measurements and output labels are finite.
The conditions are sufficient, with no minimax assertion for unequal turns.
-/
namespace SignedWalk.Circle.VariableAngle
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open AngleScale
open scoped Real

variable {X : Type} {D : Gauge X} {R ε : ℝ} {m : ℕ}
    {θ : ℕ → ℝ} {F : Placement D} {s : Word} {W : Fin (m+1) → X}

def model (θ : ℕ → ℝ) := spins J (fun i ↦ turn (θ i))

def point (F : Placement D) (R : ℝ) (θ : ℕ → ℝ) (s : Word) (i : ℕ) :=
  F.f (Bars.embed R (walk (model θ) s i))

def Observed (F : Placement D) (R : ℝ) (θ : ℕ → ℝ) (s : Word)
    (W : Fin (m+1) → X) (ε : ℝ) : Prop :=
  ∀ i, D.d (point F R θ s i.val) (W i) ≤ ε

def Angles (θ : ℕ → ℝ) (m : ℕ) := ∀ i < m, Valid (θ i)

/-- A cut separates the two closed intervals of possible measured distances.
Either the local midpoint or, near a quarter turn, the radius will do. -/
def Separates (R ε : ℝ) (θ r : ℕ → ℝ) (m : ℕ) :=
  ∀ i, i+1 < m →
    short R (θ i) (θ (i+1)) + 2*ε < r i ∧ r i < long R (θ i) (θ (i+1)) - 2*ε

def middle (R : ℝ) (θ : ℕ → ℝ) (i : ℕ) :=
  (long R (θ i) (θ (i+1)) + short R (θ i) (θ (i+1))) / 2

def Gap (R ε : ℝ) (θ : ℕ → ℝ) (m : ℕ) := ∀ i, i+1 < m →
  4*ε < long R (θ i) (θ (i+1)) - short R (θ i) (θ (i+1))

lemma middle_separates (g : Gap R ε θ m) : Separates R ε θ (middle R θ) m := by
  intro i hi
  unfold middle
  constructor <;> linarith only [g i hi]

lemma two_chords (hR : 0 < R) (angles : Angles θ m) (F : Placement D) (s : Word)
    {i : ℕ} (hi : i+1 < m) :
    D.d (point F R θ s i) (point F R θ s (i+2)) =
      if s i = s (i+1) then long R (θ i) (θ (i+1)) else short R (θ i) (θ (i+1)) := by
  rw [point,point,F.iso]
  exact signed_chord hR (angles i (by omega)) (angles (i+1) hi)
    (walk (model θ) s i) (s i) (s (i+1))

variable {r : ℕ → ℝ}

theorem read_chord (hR : 0 < R) (angles : Angles θ m)
    (cut : Separates R ε θ r m) (data : Observed F R θ s W ε)
    {i : ℕ} (hi : i+1 < m) :
    r i < D.d (extend W i) (extend W (i+2)) ↔ s i = s (i+1) := by
  have observed (j : ℕ) (hj : j ≤ m) : D.d (point F R θ s j) (extend W j) ≤ ε := by
    rw [extend,dite_eq_left hj]
    exact data ⟨j,by omega⟩
  have hs := perturb D _ _ _ _ ε ε (observed i (by omega)) (observed (i+2) hi)
  rw [two_chords hR angles F s hi] at hs
  obtain ⟨ls,lg⟩ := cut i hi
  by_cases h : s i = s (i+1)
  · rw [ite_eq_left h] at hs
    exact iff_of_true (by linarith) h
  · rw [ite_eq_right h] at hs
    exact iff_of_false (by linarith) h

def word (D : Gauge X) (r : ℕ → ℝ) (W : Fin (m+1) → X) : Word
  | 0 => true
  | i+1 => if r i < D.d (extend W i) (extend W (i+2)) then word D r W i else !(word D r W i)

theorem read_signs (hR : 0 < R) (angles : Angles θ m)
    (cut : Separates R ε θ r m) (data : Observed F R θ s W ε)
    {i : ℕ} (hi : i < m) :
    word D r W i = orient (s 0) (s i) := by
  induction i with
  | zero => rw [word]; cases s 0 <;> rfl
  | succ i ih =>
    rw [word,ih (by omega)]
    have eq := read_chord hR angles cut data hi
    by_cases h : s i = s (i+1)
    · rw [ite_eq_left (eq.mpr h), h]
    · rw [ite_eq_right (mt eq.mp h)]
      cases a : s 0 <;> cases b : s i <;> cases c : s (i+1) <;> simp_all [orient]

theorem replay (hR : 0 < R) (angles : Angles θ m)
    (cut : Separates R ε θ r m) (data : Observed F R θ s W ε)
    {j : ℕ} (hj : j ≤ m) :
    walk (model θ) (word D r W) j =
      (if s 0 then walk (model θ) s j else (model θ).mirror (walk (model θ) s j)) := by
  induction j with
  | zero => simp [walk,(model θ).fixed]
  | succ i ih =>
    rw [walk,read_signs hR angles cut data (i:=i) (by omega),ih (by omega),walk]
    cases s 0 <;> simp [orient,(model θ).conjugate]

def read (D : Gauge X) (θ r : ℕ → ℝ) (W : Fin (m+1) → X) (i j : Fin (m+1)) :=
  decide (walk (model θ) (word D r W) i.val = walk (model θ) (word D r W) j.val)

theorem read_correct (hR : 0 < R) (angles : Angles θ m)
    (cut : Separates R ε θ r m) (data : Observed F R θ s W ε)
    (i j : Fin (m+1)) :
    read D θ r W i j = true ↔ point F R θ s i.val = point F R θ s j.val := by
  have he (x y : State) : F.f (Bars.embed R x) = F.f (Bars.embed R y) ↔ x=y :=
    ⟨fun h ↦ Bars.embed_inj hR (F.inj h), fun h ↦ by rw [h]⟩
  have hm (x y : State) : (model θ).mirror x = (model θ).mirror y ↔ x=y := by
    constructor
    · intro h
      have h' := congrArg (model θ).mirror h
      rwa [(model θ).invol,(model θ).invol] at h'
    · exact congrArg _
  rw [read,decide_eq_true_eq,replay hR angles cut data (j:=i.val) (by omega),
    replay hR angles cut data (j:=j.val) (by omega),point,point,he]
  cases s 0 <;> simp only [Bool.false_eq_true,ite_true,ite_false,hm]

/-- Comparison with the midpoint of the two predicted chord lengths. -/
theorem variable_gap (hR : 0 < R) (angles : Angles θ m)
    (g : Gap R ε θ m) (data : Observed F R θ s W ε)
    (i j : Fin (m+1)) :
    read D θ (middle R θ) W i j = true ↔ point F R θ s i.val = point F R θ s j.val :=
  read_correct hR angles (middle_separates g) data i j

#print axioms two_chords
#print axioms read_signs
#print axioms variable_gap

def total (θ : ℕ → ℝ) (m : ℕ) := ∑ i ∈ Finset.range m, defect (θ i)

lemma adjacent_le_total (θ : ℕ → ℝ) {i : ℕ} (hi : i+1 < m) :
    defect (θ i) + defect (θ (i+1)) ≤ total θ m := by
  have hn (n : ℕ) : 0 ≤ total θ n := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have sub : total θ (i+2) ≤ total θ m :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hi) (fun _ _ _ ↦ abs_nonneg _)
  apply le_trans _ sub
  unfold total
  rw [Finset.sum_range_succ,Finset.sum_range_succ,add_assoc]
  exact le_add_of_nonneg_left (hn i)

theorem radius_separates (hR : 0 < R)
    (near : 2*ε/R + total θ m < 1) : Separates R ε θ (fun _ ↦ R) m := by
  intro i hi
  exact near_bounds hR (lt_of_le_of_lt (add_le_add_right (adjacent_le_total θ hi) _) near)

/-- The angular condition also implies the midpoint criterion itself. -/
theorem gap_of_total (hR : 0 < R) (near : 2*ε/R + total θ m < 1) :
    Gap R ε θ m := by
  intro i hi
  obtain ⟨hl,hu⟩ := radius_separates hR near i hi
  linarith

/-- A single threshold, exactly R, works under the angular sum bound. -/
theorem near_quarter (hR : 0 < R) (angles : Angles θ m)
    (near : 2*ε/R + (∑ i ∈ Finset.range m, |θ i - π/2|) < 1)
    (data : Observed F R θ s W ε) (i j : Fin (m+1)) :
    read D θ (fun _ ↦ R) W i j = true ↔ point F R θ s i.val = point F R θ s j.val :=
  read_correct hR angles (radius_separates hR near) data i j

#print axioms gap_of_total
#print axioms near_quarter

end
end SignedWalk.Circle.VariableAngle

