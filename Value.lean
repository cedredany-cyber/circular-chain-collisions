import Levels
import Spatial
import CodesAdverse
import BarsLabels
namespace SignedWalk.Circle.Radix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

open Finset
namespace Input
variable (I : Input)

def Z (x : Word) := (I.err (range I.m) x).val.1
theorem value (p : ℕ → Plane) (A B C D : Plane) (x : Word) (u v w z : Bool)
    (odd : ∃ k, I.m = 2*k+1)
    (h : Bars.coded 1 I.rotations I.m p A B C D x u v w z) (hg : ok A B C D) :
    area p I.m A B C D = (Hull.a+Hull.b)*(Hull.c+Hull.b*I.Z x)/2 := by
  obtain ⟨hp,ha,hb,hc,hd⟩ := h
  simp only [one_mul] at hp ha hb hc hd
  have hA : |A.1| = Hull.a := by rw [ha];simp [Bars.embed,Bars.scale,Bars.horizontal_val];split <;> norm_num [Bars.a,Hull.a]
  have hB : |B.1| = Hull.b := by rw [hb];simp [Bars.embed,Bars.scale,Bars.horizontal_val];split <;> norm_num [Bars.b,Bars.H,Bars.c,Hull.b]
  have hC : |C.2| = Hull.c := by rw [hc];simp [Bars.embed,Bars.scale,Bars.vertical_val];split <;> norm_num [Bars.c,Hull.c]
  have hE := I.small_error x (Finset.Subset.refl _)
  have ho : (ideal I.model x I.m).val.1 = 0 := by
    obtain ⟨k,hk⟩ := odd
    rw [hk];exact odd_end _ _ _
  have aux := last_abs _ _ z ho hE
  change D = Bars.embed Bars.b (Bars.quarter (act J (walk I.model x I.m)) z) at hd
  rw [I.path] at hd
  have ht := components hE
  have g : Hull.b - 1 < Hull.b*(I.err (range I.m) x).val.1 := by
    unfold Hull.b; linarith [ht.2.1]

  have xh : |D.1| ≤ 1 := by rw [hd];exact aux.1
  have yh : |D.2| = Hull.b*I.Z x := by rw [hd];exact aux.2
  have high : 225 ≤ |D.2| := by
    rw [yh]
    exact le_trans (by norm_num [Hull.b]) g.le
  have yd : |D.2| ≤ Hull.b := by
    rw [yh]
    exact mul_le_of_le_one_right (by norm_num [Hull.b]) ht.2.2
  rw [area,Hull.favourable_area hA hB hC xh high yd (I.strips x p hp) hg,yh]

theorem reduced (x : Word) (g : I.good x) :
    I.err (range I.m) x = profile (after I.s I.tests) (I.o ^ sigma (range I.m) x)
        I.seen (test (range I.m) x) := by
  unfold err rows
  rw [List.map_append,append,after_map,clear]
  · rfl
  · simpa [good] using g

lemma last_small (x : Word) (g : I.good x) (h : I.tests ≠ []) :
    δ (I.err (range I.m) x) ≤ I.s/4 := by
  have hv : ∀ n ∈ I.seen.map (test (range I.m) x), (n.natAbs:ℝ) ≤ 2 := by
    intro n hn
    obtain ⟨r,h,rfl⟩ := List.mem_map.mp hn
    simpa only [Int.cast_ofNat] using bounded (Finset.Subset.refl _) x (I.tiny _ h)
  have hc := I.ctrl x (Finset.Subset.refl _)
  rw [rows,after_append] at hc
  have hw := next_bound I.tests I.s I.hs
  have hx : after I.s I.tests ≤ I.s/128 := by
    cases he : I.tests with
    | nil => contradiction
    | cons a l => exact (next_bound l _ (by linarith [I.hs] : 0 < I.s/128)).2
  have hn := tail _ _ (I.o ^ sigma (range I.m) x) hw.1 (by linarith [I.small,hw.2]) 2 (by norm_num) hv
    (by rw [after_map];exact hc.trans (by linarith [(next_bound I.seen _ hw.1).1]))
  rw [I.reduced x g];unfold profile
  linarith [I.hs]
end Input

namespace Code
variable {V C W : Type} [Fintype V] [Fintype C] (A : Code V C W)
variable {q : ℝ} (h : A.Admissible q)
lemma sigma_ref {x : Word} {w : Codes.Word V C} (fit : A.agrees x w)
    (ck : Codes.Checks A.φ w) : sigma (range A.m) x = w none :=
  (sum_congr rfl fun _ hi => fit _ (mem_range.mp hi)).trans (A.all_total w ck)
def outputState (q : ℝ) (w : Codes.Word V C) :=
  profile (after A.s A.core) (offset q) A.vs (Codes.output A.out w)
theorem maps {x : Word} {w : Codes.Word V C} (fit : A.agrees x w)
    (hn : Codes.Normal w) (ck : Codes.Checks A.φ w) :
    (A.book q h).err (range A.m) x = A.outputState q w := by
  let I := A.book q h
  have g : I.good x := (A.checks h fit).mpr ck
  have v (j : W) : test (range A.m) x (Codes.outCol A.out A.order j) =
      Codes.output A.out w j := by
    rw [Codes.output_as_sum A.perm]
    exact sum_congr rfl fun i hi => by rw [fit i (mem_range.mp hi)]
  change I.err (range I.m) x = _
  rw [I.reduced x g]
  change profile (after A.s A.core) ((offset q)^sigma (range A.m) x) A.aux _ = _
  rw [A.sigma_ref fit ck,hn.2,zpow_one]
  unfold aux outputState profile
  rw [List.map_map];simp only [Function.comp_def];exact congrArg (fun l => step (after A.s A.core) l (offset q)) (List.map_congr_left (fun j _ => v j))

omit [Fintype V] [Fintype C] in
include h in
theorem separate {v w : Codes.Word V C} (hv : Codes.Signs v) (hw : Codes.Signs w) :
    (A.outputState q v).val.1 = (A.outputState q w).val.1 ↔
      Codes.output A.out v = Codes.output A.out w := by
  have h1 := next_bound A.core _ A.spos
  have ha : δ (offset q) ≤ after (after A.s A.core) A.vs / 100 := by
    obtain ⟨i,hi,hu⟩ := A.perm none
    have e : (1:ℝ) ≤ A.m := by exact_mod_cast (show 1 ≤ A.m by omega)
    have z := (A.book q h).budget
    change (A.m:ℝ)*δ (offset q) ≤ after A.s (A.core++A.aux)/100 at z
    rw [after_append,aux,after_map] at z
    exact (le_mul_of_one_le_left (nonneg _) e).trans z
  have bound (u : Codes.Word V C) (hu : Codes.Signs u) :
      ∀ j ∈ A.vs, -2 ≤ Codes.output A.out u j ∧ Codes.output A.out u j ≤ 2 := by
    intro j _
    unfold Codes.output
    have := hu none
    have := hu (Codes.T (.bit (A.out j)))
    omega
  unfold outputState
  rw [distinct _ _ _ _ _ h1.1 (by linarith [A.ssmall,h1.2]) (offset_budget q h.left h.right).1 ha
      (bound v hv) (bound w hw)]
  exact ⟨fun l => funext (fun i => l i (A.allv i)),fun e i _ => congrFun e i⟩

#print axioms Input.value
#print axioms Input.last_small
#print axioms maps
#print axioms separate
end Code

end
end SignedWalk.Circle.Radix
