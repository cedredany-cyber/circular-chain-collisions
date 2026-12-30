import Value
import CodesBridge
namespace SignedWalk.Circle.Radix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

open Finset
namespace Input
lemma reflect (I : Input) (x y : Word) (h : ∀ i < I.m, sign x i = -sign y i) :
    I.Z x = I.Z y := by
  have t : sigma (range I.m) x = -sigma (range I.m) y := by
    unfold sigma; rw [← sum_neg_distrib]
    exact sum_congr rfl fun i hi => h i (mem_range.mp hi)
  have f : test (range I.m) x = (fun r => -test (range I.m) y r) := by
    funext r
    unfold test;rw [← sum_neg_distrib]
    exact sum_congr rfl fun i hi => by rw [h i (mem_range.mp hi),mul_neg]
  have z : I.err (range I.m) x = (I.err (range I.m) y)⁻¹ := by
    unfold err
    rw [t,f,zpow_neg]
    exact (flip _ _ _ _).symm
  unfold Z;rw [z];rfl
lemma end_ne (I : Input) (x : Word) (odd : ∃ k, I.m=2*k+1) :
    (act J (walk I.model x I.m)).val.1 ≠ 0 := by
  have hE := I.small_error x (Finset.Subset.refl _)
  have ho : (ideal I.model x I.m).val.1 = 0 := by
    obtain ⟨k,hk⟩ := odd
    rw [hk];exact odd_end _ _ _
  have j := (ideal I.model x I.m).property
  rw [ho] at j
  have hn : (ideal I.model x I.m).val.2 ≠ 0 := by intro e;rw [e] at j;norm_num at j
  have a : (I.err (range I.m) x).val.1 ≠ 0 := by linarith [(components hE).2.1]
  rw [I.path]
  change (act J (act (ideal I.model x I.m) (I.err (range I.m) x))).val.1 ≠ 0
  simp [act,J,ho,a,hn]
end Input

namespace Edge
open Codes.Graph
variable {U : Type} [Fintype U] {n m : ℕ} (G : Inc U n) {o : ℕ → Col U n} (perm : Codes.Ordered m o)
variable {q : ℝ} (h : (enc G perm).Admissible q)
def heightKey (q : ℝ) (e : E n) :=
  ((enc G perm).outputState q (word G e false)).val.1
include h in
theorem different (e f : E n) :
    heightKey G perm q e = heightKey G perm q f ↔ e = f :=
  ((enc G perm).separate h (checked G e false).1.1 (checked G f false).1.1).trans
    (output_key G e f false false)
def signed (G : Inc U n) (e : E n) (b r : Bool) : GW U n :=
  if r then (fun a => -word G e b a) else word G e b

omit [Fintype U] in
lemma signsOk (G : Inc U n) (e : E n) (b r : Bool) : Codes.Signs (signed G e b r) := by
  intro i
  have t := (checked G e b).1.1 i
  cases r <;> simp only [signed,Bool.false_eq_true,ite_false,ite_true] <;> omega

lemma keyed (x : Word) (e : E n) (b r : Bool) (fit : (enc G perm).agrees x (signed G e b r)) :
    ((enc G perm).book q h).Z x = heightKey G perm q e := by
  let A := enc G perm
  let I := A.book q h
  have t := checked G e b
  have first (y : Word) (g : A.agrees y (word G e b)) : I.Z y = heightKey G perm q e := by
    change ((A.book q h).err (range A.m) y).val.1 = _
    rw [A.maps h g t.1 t.2]
    exact (A.separate h t.1.1 (checked G e false).1.1).mpr ((output_key G e e b false).mpr rfl)
  cases r
  · exact first x fit
  · let y := stream o (word G e b)
    have g : A.agrees y (word G e b) := fun i _ => stream_ok o t.1.1 i
    exact (I.reflect x y (fun i hi => by rw [fit i hi,g i hi]; rfl)).trans (first y g)

def score (q : ℝ) (e : E n) :=
    (Hull.a+Hull.b)*(Hull.c+Hull.b*heightKey G perm q e)/2

include h in
theorem scores (e f : E n) : score G perm q e = score G perm q f ↔ e = f := by
  rw [← different G perm h e f]
  unfold score Hull.a Hull.b Hull.c
  constructor <;> intro t <;> linarith

#print axioms keyed
#print axioms scores
end Edge

end
end SignedWalk.Circle.Radix
