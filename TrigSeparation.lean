/-
Real-angle separation on all words, with the same threshold as the code.
-/
import TrigBounds

namespace SignedWalk.Circle.Radix.Trig
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
open Finset

lemma suffix_bound {s c K : ℝ} (l : List ℤ) (hs : 0 < s) (hk : 1 ≤ K)
    (h : ∀ n ∈ l, |(n:ℝ)| ≤ K) (hc : |c| ≤ 4*K*after s l) :
    |c + rowsAngle s l| ≤ 4*K*128/127*s := by
  induction l generalizing s with
  | nil =>
    rw [after] at hc
    rw [rowsAngle,add_zero]
    nlinarith
  | cons n l ih =>
    have hv := ih (s:=s/128) (by linarith) (fun n hn => h n (by simp [hn])) hc
    have ha := alpha_bound hs
    rw [rowsAngle,add_left_comm]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_pos ha.1]
    linarith only [hv,mul_le_mul (h n (by simp)) ha.2 ha.1.le (by linarith)]

lemma gap {s c : ℝ} (l : List ℤ) (hs : 0 < s) (hu : s ≤ 1)
    (h : ∀ n ∈ l, |(n:ℝ)| ≤ 8) (hc : |c| ≤ 32*after s l)
    (bad : ¬∀ n ∈ l, n=0) :
    128 * after s l < |c + rowsAngle s l| := by
  induction l generalizing s with
  | nil => simp at bad
  | cons n l ih =>
    have hr : ∀ j ∈ l, |(j:ℝ)| ≤ 8 := fun j hj => h j (by simp [hj])
    rw [after,rowsAngle]
    by_cases hz : n=0
    · simp only [hz,Int.cast_zero,zero_mul,zero_add]
      exact ih (by linarith) (by linarith) hr hc (by simpa [hz] using bad)
    · have h1 : (1:ℝ) ≤ |(n:ℝ)| := by
        have hh : (1:ℤ) ≤ |n| := by have := abs_pos.mpr hz;omega
        exact_mod_cast hh
      have hh := suffix_bound (s:=s/128) l (by linarith) (by norm_num) hr (c:=c)
        (by rw [after] at hc;linarith only [hc])
      have ht := next_bound l (s/128) (by linarith)
      have hd : |(n:ℝ)*alpha s| - |c+rowsAngle (s/128) l| ≤ |(n:ℝ)*alpha s + (c+rowsAngle (s/128) l)| := by
        have a := abs_sub_abs_le_abs_sub ((n:ℝ)*alpha s) (-(c+rowsAngle (s/128) l))
        simpa only [abs_neg,sub_neg_eq_add] using a
      rw [abs_mul,abs_of_pos (alpha_bound hs).1] at hd
      rw [add_left_comm]
      linarith only [hd,ht.2,hh,hs,mul_le_mul h1 (alpha_lower hs hu)
        (by linarith : 0 ≤ 2*s) (abs_nonneg _)]

lemma split_rows (s : ℝ) (l t : List ℤ) :
    rowsAngle s (l++t) = rowsAngle s l + rowsAngle (after s l) t := by
  induction l generalizing s with
  | nil => simp [after,rowsAngle]
  | cons n l ih => simp only [List.cons_append,rowsAngle,after,ih,add_assoc]

lemma clear_rows (s : ℝ) (l : List ℤ) (h : ∀ n ∈ l, n=0) :
    rowsAngle s l = 0 := by
  induction l generalizing s with
  | nil => rfl
  | cons n l ih =>
    rw [rowsAngle,h n (by simp),ih _ (fun j hj => h j (by simp [hj]))]
    simp

lemma weights (m : ℕ) (x : Word) (l : List Row) (K : ℤ)
    (h : ∀ r ∈ l, light m K r) :
    ∀ n ∈ l.map (test (range m) x), |(n:ℝ)| ≤ (K:ℝ) := by
  intro n hn
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hn
  have hh := bounded (Finset.Subset.refl _) x (h _ hr)
  have he (n : ℤ) : (n.natAbs:ℝ) = |(n:ℝ)| := by
    rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
  rw [he] at hh
  exact hh

variable {V C W : Type} (A : Code V C W)
theorem real_gap {q : ℝ} (h : A.Admissible q) (x : Word) :
    let E := error A q (range A.m) x
    let I := A.book q h
    (I.good x → |E| < I.γ/4) ∧ (¬ I.good x → I.γ < |E|) := by
  let c := (sigma (range A.m) x : ℝ)*eta q
  let l := A.core.map (test (range A.m) x)
  let t := A.aux.map (test (range A.m) x)
  let s := after A.s A.core
  have hs : 0 < s := (next_bound _ _ A.spos).1
  have hc : |c| ≤ 4*2*after s t := by
    have hm := count_bound (Finset.Subset.refl (range A.m)) x
    have he (n : ℤ) : (n.natAbs:ℝ) = |(n:ℝ)| := by
      rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
    rw [he] at hm
    have hu := eta_bounds h.left
    have hh := mul_le_mul hm hu.2 hu.1.le (Nat.cast_nonneg _)
    have hma : after s t = A.margin := by
      unfold t s Code.margin
      rw [after_map,after_append]
    unfold c
    rw [abs_mul,abs_of_pos hu.1,hma]
    linarith only [hh,h.fine,A.margin_small.1]
  have hw : ∀ n ∈ t, |(n:ℝ)| ≤ 2 := by
    simpa only [Int.cast_ofNat] using weights A.m x A.aux 2 (A.book q h).tiny
  have hv := suffix_bound t hs (by norm_num) hw hc
  have hg : (A.book q h).good x ↔ ∀ n ∈ l, n=0 := by
    unfold Input.good l
    simp only [List.mem_map,forall_exists_index,and_imp]
    constructor
    · rintro a _ r hr rfl; exact a r hr
    · intro a r hr;exact a _ r hr rfl
  have ee : error A q (range A.m) x = c + rowsAngle s t + rowsAngle A.s l := by
    unfold error
    rw [List.map_append,split_rows,after_map]
    unfold l c s t
    ring
  dsimp only
  rw [ee,hg]
  change ((∀ n ∈ l, n=0) → _ < (128*s)/4) ∧ (¬ (∀ n ∈ l, n=0) → 128*s < _)
  constructor
  · intro ok
    rw [clear_rows _ _ ok,add_zero]
    linarith
  · intro bad
    have hh : ∀ n ∈ l, |(n:ℝ)| ≤ 8 := by
      simpa only [Int.cast_ofNat] using weights A.m x A.core 8 (A.book q h).wt
    have hm : after A.s l=s := after_map _ _ _
    have hc' : |c + rowsAngle s t| ≤ 32*after A.s l := by rw [hm];linarith
    have hb := gap l A.spos (by linarith [A.ssmall]) hh hc' bad
    rwa [hm] at hb

#print axioms gap
#print axioms real_gap
end
end SignedWalk.Circle.Radix.Trig
