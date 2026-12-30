/-
On a normalized successful model the real angular error has positive sign.
-/
import TrigSeparation
import Value

namespace SignedWalk.Circle.Radix.Trig
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
open Finset

lemma rows_nonnegative (s : ℝ) (l : List ℤ) (hs : 0 < s) (h : ∀ i ∈ l, 0 ≤ i) :
    0 ≤ rowsAngle s l := by
  induction l generalizing s with
  | nil => exact le_rfl
  | cons n l ih =>
    rw [rowsAngle]
    exact add_nonneg
      (mul_nonneg (by exact_mod_cast (h n (by simp))) (alpha_bound hs).1.le)
      (ih _ (by linarith) (fun i hi => h i (by simp [hi])))

variable {V C W : Type} [Fintype V] [Fintype C] (A : Code V C W)
theorem normalized_error {q : ℝ} (h : A.Admissible q) {x : Word} {w : Codes.Word V C}
    (fit : A.agrees x w) (hn : Codes.Normal w) (ck : Codes.Checks A.φ w) :
    let E := error A q (range A.m) x
    E = eta q + rowsAngle (after A.s A.core) (A.vs.map (Codes.output A.out w)) ∧
    0 < E ∧ E ≤ eta q + 8*(A.book q h).γ/127 ∧ E < (A.book q h).γ/4 := by
  let l := A.vs.map (Codes.output A.out w)
  let s := after A.s A.core
  have hs : 0 < s := (next_bound _ _ A.spos).1
  have hg := (A.checks h fit).mpr ck
  have ht (j : W) : test (range A.m) x (Codes.outCol A.out A.order j) =
      Codes.output A.out w j := by
    rw [Codes.output_as_sum A.perm]
    exact sum_congr rfl fun i hi => by rw [fit i (mem_range.mp hi)]
  have he : error A q (range A.m) x = eta q + rowsAngle s l := by
    have hc : ∀ n ∈ A.core.map (test (range A.m) x), n=0 := by
      intro n hmem
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hmem
      exact hg r hr
    rw [error,A.sigma_ref fit ck,hn.2,Int.cast_one,one_mul,List.map_append,split_rows,
      clear_rows _ _ hc,zero_add,after_map]
    unfold Code.aux
    simp only [List.map_map,Function.comp_def,ht,l,s]
  have hb : ∀ i ∈ l, i=0 ∨ i=2 := by
    intro i hi
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
    unfold Codes.output
    rcases hn.1 (Codes.T (.bit (A.out j))) with hw|hw <;> norm_num [hw,hn.2]
  have hl := rows_nonnegative s l hs (fun i hi => by rcases hb i hi with rfl|rfl <;> norm_num)
  have hc : ∀ i ∈ l, |(i:ℝ)| ≤ 2 := by
    intro i hi
    rcases hb i hi with rfl|rfl <;> norm_num
  have ha := suffix_bound (c:=0) l hs (by norm_num) hc
    (by rw [abs_zero];exact mul_nonneg (by norm_num) (next_bound l s hs).1.le)
  rw [zero_add,abs_of_nonneg hl] at ha
  have hm := (real_gap A h x).1 hg
  refine ⟨he,?_,?_,lt_of_le_of_lt (le_abs_self _) hm⟩
  · rw [he];exact add_pos_of_pos_of_nonneg (eta_bounds h.left).1 hl
  · rw [he]
    change _ ≤ eta q + 8*(128*s)/127
    linarith

#print axioms normalized_error
end
end SignedWalk.Circle.Radix.Trig
