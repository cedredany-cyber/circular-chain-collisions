import Separation
import Perturbed
namespace SignedWalk.Circle.Radix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

open Finset
abbrev Row := ℕ → ℤ
def valAt (i : ℕ) (r : Row) : ℤ := r i
def letter (s : ℝ) (base : State) (rows : List Row) (i : ℕ) : State :=
  step s (rows.map (valAt i)) base
def sign (x : Word) (i : ℕ) : ℤ := if x i then 1 else -1
def sigma (u : Finset ℕ) (x : Word) : ℤ := ∑ i ∈ u, sign x i
def test (u : Finset ℕ) (x : Word) (r : Row) : ℤ := ∑ i ∈ u, r i * sign x i
lemma signs (x : Word) (i : ℕ) (t : State) :
    sense t (x i) = t ^ sign x i := by
  cases h : x i <;> simp [sign,sense,h]; rfl
lemma gather (u : Finset ℕ) (a : State) (f : ℕ → ℤ) :
    ∏ i ∈ u, a ^ f i = a ^ (∑ i ∈ u, f i) := by
  induction u using Finset.induction_on with
  | empty => simp
  | @insert i u h ih => rw [prod_insert h, sum_insert h, ih,zpow_add]
lemma factor (s : ℝ) (a b : State) (l : List ℤ) :
    step s l (a*b) = a * step s l b := by
  induction l generalizing s with
  | nil => rfl
  | cons n l ih => rw [step,step,ih,mul_left_comm]
theorem collect (s : ℝ) (a : State) (rows : List Row) (x : Word) (u : Finset ℕ) :
    (∏ i ∈ u, sense (letter s a rows i) (x i)) =
      step s (rows.map (test u x)) (a ^ sigma u x) := by
  induction rows generalizing s with
  | nil =>
    simp only [signs,letter,List.map_nil,step]
    exact gather _ _ _
  | cons r rows ih =>
    have e (i : ℕ) : sense (letter s a (r::rows) i) (x i) =
        turn s ^ (r i * sign x i) * sense (letter (s/128) a rows i) (x i) := by
      rw [signs,signs]
      simp only [letter,List.map_cons,step,valAt,mul_zpow,zpow_mul]
    simp only [e,prod_mul_distrib,gather,ih,List.map_cons,step,test]
theorem product_walk (t : ℕ → State) (x : Word) (m : ℕ) :
    walk (spins J t) x m = ∏ i ∈ range m, sense (t i) (x i) := by
  induction m with
  | zero => rw [walk,range_zero,prod_empty]; rfl
  | succ m ih =>
    rw [walk,prod_range_succ,ih,mul_comm]
    rfl
theorem endpoint (s : ℝ) (o : State) (rows : List Row) (x : Word) (m : ℕ) :
    walk (spins J (letter s (J*o) rows)) x m =
    J ^ sigma (range m) x * step s (rows.map (test (range m) x)) (o ^ sigma (range m) x) := by
  rw [product_walk,collect,mul_zpow,factor]

def light (m : ℕ) (k : ℤ) (r : Row) := ∑ i ∈ range m, |r i| ≤ k
lemma bounded {u : Finset ℕ} {m : ℕ} (hu : u ⊆ range m) (x : Word) {r : Row}
    {k : ℤ} (h : light m k r) : ((test u x r).natAbs:ℝ) ≤ k := by
  have ht : |test u x r| ≤ ∑ i ∈ u, |r i| := by
    refine (abs_sum_le_sum_abs _ u).trans (sum_le_sum ?_)
    intro i _
    by_cases v : x i <;> simp [sign,v]
  have hb : ∑ i ∈ u, |r i| ≤ ∑ i ∈ range m, |r i| :=
    sum_le_sum_of_subset_of_nonneg hu (fun _ _ _ => abs_nonneg _)
  have he : |test u x r| ≤ k := ht.trans (hb.trans h)
  have ho : ((test u x r).natAbs:ℤ) ≤ k := by rw [Int.natCast_natAbs];exact he
  simpa only [Int.cast_natCast] using (Int.cast_le (R := ℝ)).mpr ho

lemma count_bound {u : Finset ℕ} {m : ℕ} (hu : u ⊆ range m) (x : Word) :
    ((sigma u x).natAbs:ℝ) ≤ (m:ℝ) := by
  have h : light m (m:ℤ) (fun _ => 1) := by simp [light]
  simpa [sigma,test] using bounded hu x h

lemma sums (s : ℝ) (base : State) (rows : List Row) (m : ℕ)
    (hs : 0 < s) (h1 : s ≤ 1) (hm : ∀ r ∈ rows, light m 8 r)
    (ha : (m:ℝ)*δ base ≤ after s rows/100) :
    (∑ i ∈ range m, δ (letter s base rows i)) ≤ (32*128/127+1/100)*s := by
  induction rows generalizing s with
  | nil =>
    simp only [letter,List.map_nil,step,sum_const,card_range,nsmul_eq_mul]
    rw [after] at ha
    linarith
  | cons r rows ih =>
    have v := ih (s/128) (by linarith) (by linarith) (fun a h => hm a (by simp [h])) ha
    have hc : ∑ i ∈ range m, ((r i).natAbs:ℝ) ≤ 8 := by
      have hh := hm r (by simp)
      unfold light at hh
      have hx (n : ℤ) : (n.natAbs:ℤ) = |n| := Int.natCast_natAbs _
      have hh' : ∑ i ∈ range m, ((r i).natAbs:ℤ) ≤ 8 := by simp_rw [hx];exact hh
      exact_mod_cast hh'
    have h (i : ℕ) : δ (letter s base (r::rows) i) ≤
        ((r i).natAbs:ℝ) * δ (turn s) + δ (letter (s/128) base rows i) :=
      (sub _ _).trans (add_le_add (int_bound _ _) le_rfl)
    apply (sum_le_sum (fun i (_ : i ∈ range m) => h i)).trans
    rw [sum_add_distrib,←sum_mul]
    have ht := mul_le_mul hc (turnBounds s hs h1).2 (nonneg _) (by norm_num)
    linarith

lemma total (s : ℝ) (o : State) (rows : List Row) (m : ℕ)
    (hs : 0 < s) (h1 : s ≤ 1) (hm : ∀ r ∈ rows, light m 8 r)
    (ha : (m:ℝ)*δ o ≤ after s rows/100) :
    cost (spins J (letter s (J*o) rows)) m < 3227*s/100 := by
  have hc (t : ℕ → State) (n : ℕ) :
      cost (spins J t) n = ∑ i ∈ range n, ds (t i) J := by
    induction n with
    | zero => simp [cost]
    | succ n ih => rw [cost,ih,sum_range_succ]; rfl
  have e (i : ℕ) : ds (letter s (J*o) rows i) J = δ (letter s o rows i) := by
    unfold letter
    rw [factor,mul_comm J,move]
  simp only [hc,e]
  linarith [sums s o rows m hs h1 hm ha]

#print axioms endpoint
#print axioms total

end
end SignedWalk.Circle.Radix
