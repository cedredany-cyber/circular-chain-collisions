/-
Recursive pole lengths and the location of their centre.
-/
import Bars

namespace SignedWalk.Circle.Bars
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

/-- Distance between unit poles i and j at perpendicular dimension k+1. -/
def segment (w : State) (k i j : ℕ) :=
  Real.sqrt (dot (k+1)
    (residual 1 (simplex w (k+1) i) (simplex w (k+1) j))
    (residual 1 (simplex w (k+1) i) (simplex w (k+1) j)))

theorem segment_sq (w : State) (k i j : ℕ) :
    segment w k i j ^ 2 = 2 - 2*dot (k+1) (simplex w (k+1) i) (simplex w (k+1) j) := by
  unfold segment
  rw [Real.sq_sqrt (dot_pos _ _),dot_residual,simplex_unit,simplex_unit]
  ring

theorem initial_segment (w : State) : segment w 0 0 1 = 2 := by
  have hh := segment_sq w 0 0 1
  apply sq_nonneg_eq (a := segment w 0 0 1) (Real.sqrt_nonneg _) (by norm_num)
  norm_num [simplex,dot] at hh
  norm_num
  exact hh

theorem new_segment (w : State) (k i : ℕ) (hi : i ≤ k+1) :
    segment w (k+1) i (k+2) = chord w := by
  apply sq_nonneg_eq (a := segment w (k+1) i (k+2)) (b := chord w)
    (Real.sqrt_nonneg _) (pos _ _)
  rw [segment_sq,chord_sq]
  have ha : simplex w (k+2) (k+2) = apex (k+1) := by rw [simplex]; simp
  rw [ha,dot,dot_apex le_rfl]
  rw [simplex]
  simp [apex,base,show i ≠ k+2 by omega]

theorem old_segment (w : State) (k i j : ℕ) (hi : i ≤ k+1) (hj : j ≤ k+1) :
    segment w (k+1) i j = |w.val.2| * segment w k i j := by
  apply sq_nonneg_eq (a := segment w (k+1) i j) (b := |w.val.2| * segment w k i j) (Real.sqrt_nonneg _)
    (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))
  rw [mul_pow,sq_abs,segment_sq,segment_sq,dot_restrict w k _ hj]
  have ha : simplex w (k+2) i = base w (k+1) (simplex w (k+1) i) := by
    rw [simplex]
    simp [show i ≠ k+2 by omega]
  rw [ha,dot_symm _ (base _ _ _),dot_base w le_rfl,dot_symm _ (simplex w (k+1) j)]
  simp [base]
  linarith only [w.property]

theorem all_segments (w : State) (k : ℕ) {i j : ℕ} (hij : i < j) (hj : j ≤ k+1) :
    segment w k i j =
      |w.val.2|^(k+1-j) * (if j=1 then 2 else chord w) := by
  induction k with
  | zero =>
    rw [show i=0 by omega,show j=1 by omega,initial_segment]
    norm_num
  | succ k ih =>
    by_cases h : j=k+2
    · subst j
      rw [new_segment w k i (by omega)]
      simp
    · rw [old_segment w k i j (by omega) (by omega),ih (by omega),
        show k+1+1-j = k+1-j+1 by omega,pow_succ]
      ring

/-- In every nonzero dual direction at least one pole has strictly positive
projection. The opposite direction gives the other strict inequality. -/
theorem strict_support (w : State) (hs : 0 < w.val.2) (hc : w.val.1 < 0)
    (k : ℕ) (x : Vec) (hne : ∃ j < k+1, x j ≠ 0) :
    ∃ i ≤ k+1, 0 < dot (k+1) x (simplex w (k+1) i) := by
  induction k with
  | zero =>
    obtain ⟨j,hj,hx⟩ := hne
    rw [show j=0 by omega] at hx
    rcases lt_or_gt_of_ne hx with h|h
    · exact ⟨0,by omega,by simpa [dot,simplex] using h⟩
    · exact ⟨1,by omega,by simpa [dot,simplex] using h⟩
  | succ k ih =>
    by_cases ha : 0 < x (k+1)
    · refine ⟨k+2,le_rfl,?_⟩
      have hh : simplex w (k+2) (k+2) = apex (k+1) := by rw [simplex]; simp
      rw [hh,dot,dot_apex le_rfl]
      simpa [apex] using ha
    by_cases hn : ∃ j < k+1, x j ≠ 0
    · obtain ⟨i,hi,hu⟩ := ih hn
      refine ⟨i,by omega,?_⟩
      rw [dot_restrict w k x hi]
      exact add_pos_of_pos_of_nonneg (mul_pos hs hu)
        (mul_nonneg_of_nonpos_of_nonpos (le_of_not_gt ha) hc.le)
    · have hz : ∀ j < k+1, x j = 0 := by
        intro j hj
        exact Classical.byContradiction (fun h => hn ⟨j,hj,h⟩)
      obtain ⟨j,hj,hx⟩ := hne
      have h' : x (k+1) ≠ 0 := by
        by_cases he : j=k+1
        · rwa [← he]
        · exact False.elim (hx (hz j (by omega)))
      refine ⟨0,Nat.zero_le _,?_⟩
      rw [dot_restrict w k x (Nat.zero_le _),dot_zero x _ hz,mul_zero,zero_add]
      exact mul_pos_of_neg_of_neg (lt_of_le_of_ne (le_of_not_gt ha) h') hc

#print axioms all_segments
#print axioms strict_support

/-- The extension step keeps the old weights, adds the weight -cos ω times
the old total, and hence multiplies the total by 1 - cos ω. -/
def mass (w : State) (k : ℕ) : ℝ := 2*(1-w.val.1)^k
def weight (w : State) : Vec := fun i =>
  if i < 2 then 1 else (-w.val.1) * mass w (i-2)

theorem weight_pos (w : State) (hc : w.val.1 < 0) (i : ℕ) : 0 < weight w i := by
  unfold weight mass
  split
  · exact one_pos
  · exact mul_pos (neg_pos.mpr hc) (mul_pos (by norm_num) (pow_pos (by linarith) _))

theorem total (w : State) (k : ℕ) : dot (k+2) (weight w) (fun _ => 1) = mass w k := by
  induction k with
  | zero => norm_num [dot,weight,mass]
  | succ k ih =>
    rw [dot,ih]
    have h : weight w (k+2) = (-w.val.1) * mass w k := by simp [weight]
    rw [h]
    unfold mass
    rw [pow_succ]
    ring

theorem distribute {n : ℕ} (x y z : Vec) (r : ℝ) (h : ∀ i < n, y i = r*z i) :
    dot n x y = r*dot n x z := by
  induction n with
  | zero => simp [dot]
  | succ n ih =>
    rw [dot,ih (fun i hi => h i (by omega)),dot,h n (by omega)]
    ring

def col (w : State) (k j : ℕ) : Vec := fun i => simplex w (k+1) i j

theorem balanced (w : State) (k : ℕ) (j : ℕ) (hj : j < k+1) :
    dot (k+2) (weight w) (col w k j) = 0 := by
  induction k with
  | zero => norm_num [dot,weight,col,simplex]
  | succ k ih =>
    rw [dot]
    have hn : col w (k+1) j (k+2) = apex (k+1) j := by
      unfold col
      rw [simplex]
      simp
    rw [hn]
    by_cases h : j=k+1
    · subst j
      have hh : ∀ i < k+2, col w (k+1) (k+1) i = w.val.1 * (fun _ => (1:ℝ)) i := by
        intro i hi
        unfold col
        rw [simplex]
        simp [base,show i ≠ k+2 by omega]
      rw [distribute _ _ _ _ hh,total]
      simp [weight,apex]
    · have hh : ∀ i < k+2, col w (k+1) j i = w.val.2 * col w k j i := by
        intro i hi
        unfold col
        rw [simplex]
        simp [base,show i ≠ k+2 by omega,h]
      rw [distribute _ _ _ _ hh, ih (by omega)]
      simp [apex,h]

#print axioms weight_pos
#print axioms total
#print axioms balanced
end
end SignedWalk.Circle.Bars
