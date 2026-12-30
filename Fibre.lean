import Encoder
import Mathlib.Data.Fintype.BigOperators
namespace SignedWalk.Circle.Radix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

open Finset
namespace Code
variable {V C W : Type} [Fintype V] [Fintype C] (A : Code V C W)
theorem odd : ∃ k, A.m = 2*k+1 := by
  have hc : #(range A.m) = #(univ : Finset (Codes.Label V C)) := by
    refine card_bij (fun i _ => A.order i) (fun _ _ => mem_univ _) ?_ ?_
    · exact fun _ h _ g => A.perm.inj (mem_range.mp h) (mem_range.mp g)
    · intro a _
      obtain ⟨i,⟨hi,he⟩,_⟩ := A.perm a
      exact ⟨i,mem_range.mpr hi,he⟩
  simp [Codes.Label] at hc
  exact ⟨Fintype.card (Codes.Cell V C),by omega⟩

lemma all_total (w : Codes.Word V C) (ok : Codes.Checks A.φ w) :
    ∑ i ∈ range A.m, w (A.order i) = w none := by
  have h : ∑ i ∈ range A.m, w (A.order i) = ∑ a, w a := by
    refine sum_bij (fun i _ => A.order i) (fun _ _ => mem_univ _) ?_ ?_ (fun _ _ => rfl)
    · exact fun _ h _ g => A.perm.inj (mem_range.mp h) (mem_range.mp g)
    · intro a _
      obtain ⟨i,⟨hi,he⟩,_⟩ := A.perm a
      exact ⟨i,mem_range.mpr hi,he⟩
  have pair (a : Codes.Cell V C) : w (some (a,true)) + w (some (a,false)) = 0 := ok (.pair a)
  rw [h,Fintype.sum_option,Fintype.sum_prod_type]
  simp [pair]

omit [Fintype V] [Fintype C] in
lemma interval {i j : ℕ} (hj : j ≤ A.m) (f : ℕ → ℤ) :
    ∑ t ∈ range A.m, (if i ≤ t ∧ t < j then f t else 0) =
      ∑ t ∈ range j \ range i, f t := by
  rw [←sum_filter]
  congr 1
  ext t
  simp
  omega

variable {q : ℝ} (h : A.Admissible q)
theorem physical_return {x : Word} {w : Codes.Word V C} (fit : A.agrees x w)
    {i j : ℕ} (hi : i ≤ j) (hj : j ≤ A.m) :
    let I := A.book q h
    walk I.model x i = walk I.model x j ↔
      Codes.Returns A.φ A.out [] w (Codes.restrict A.order i j) := by
  let S := Codes.restrict A.order i j
  let u := range j \ range i
  have hu : u ⊆ range A.m := sdiff_subset.trans (range_mono hj)
  have f (r : Row) :
      test u x r = ∑ k ∈ range A.m, if i ≤ k ∧ k < j then r k * w (A.order k) else 0 := by
    rw [A.interval hj (fun k => r k * w (A.order k))]
    exact sum_congr rfl fun k hk => by rw [fit k (mem_range.mp (hu hk))]
  have e (r : Codes.Row V C) : test u x (Codes.col A.φ A.order r) =
      Codes.row A.φ (Codes.mask w S) r := by
    rw [f];exact (Codes.mask_as_sum A.perm _ _ _ i j hj).symm
  have v (r : W) : test u x (Codes.outCol A.out A.order r) =
      Codes.output A.out (Codes.mask w S) r := by
    rw [f];exact (Codes.mask_output_as_sum A.perm _ _ _ i j hj).symm
  have s (hc : Codes.Checks A.φ (Codes.mask w S)) :
      sigma u x = Codes.total [] (Codes.mask w S) := by
    rw [Codes.total_ref hc,← A.all_total _ hc]
    have eq : ∑ k ∈ range A.m, Codes.mask w S (A.order k) =
        ∑ k ∈ range A.m, if i ≤ k ∧ k < j then w (A.order k) else 0 := by
      refine sum_congr rfl fun k hk => ?_
      simp only [Codes.mask,S,Codes.in_restrict A.perm hj i (mem_range.mp hk)]
    rw [eq,A.interval hj (fun k => w (A.order k))]
    exact sum_congr rfl fun k hk => fit k (mem_range.mp (hu hk))
  dsimp only
  rw [(A.book q h).returns x hi hj]
  change ((∀ r ∈ A.core++A.aux, test u x r = 0) ∧ sigma u x = 0) ↔ _
  constructor
  · rintro ⟨ok,tot⟩
    have hc : Codes.Checks A.φ (Codes.mask w S) := by
      intro r
      rw [←e]
      exact ok _ (List.mem_append_left _ (List.mem_map.mpr ⟨r,A.allc _,rfl⟩))
    refine ⟨hc,?_,(s hc).symm.trans tot⟩
    intro r
    rw [← v]
    exact ok _ (List.mem_append_right _ (List.mem_map.mpr ⟨r,A.allv _,rfl⟩))
  · rintro ⟨hc,hv,ht⟩
    refine ⟨?_,(s hc).trans ht⟩
    intro r hr
    rcases List.mem_append.mp hr with l|l
    · obtain ⟨k,_,rfl⟩ := List.mem_map.mp l
      rw [e];exact hc _
    · obtain ⟨k,_,rfl⟩ := List.mem_map.mp l
      rw [v];exact hv _

variable [Fintype W]
def make (φ : C → Codes.Clause V) (out : W → V) {m : ℕ} (o : ℕ → Codes.Label V C)
    (perm : Codes.Ordered m o) : Code V C W :=
  ⟨m,o,perm,φ,out,univ.toList,univ.toList,by simp,by simp⟩

#print axioms physical_return
#print axioms odd
end Code

end
end SignedWalk.Circle.Radix
