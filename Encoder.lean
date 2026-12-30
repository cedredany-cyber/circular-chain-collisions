import Winner
import CodesReturn
namespace SignedWalk.Circle.Radix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

open Finset
variable {V C W : Type}
structure Code (V C W : Type) where
  m : ℕ
  order : ℕ → Codes.Label V C
  perm : Codes.Ordered m order
  φ : C → Codes.Clause V
  out : W → V
  cs : List (Codes.Row V C)
  vs : List W
  allc : ∀ r, r ∈ cs
  allv : ∀ j, j ∈ vs
namespace Code
variable (A : Code V C W)
def core := A.cs.map (Codes.col A.φ A.order)
def aux := A.vs.map (Codes.outCol A.out A.order)
def s (A : Code V C W) := 1/(1000000*((A.m:ℝ)+1))
lemma spos : 0 < A.s := by unfold s; positivity
lemma ssmall : A.s ≤ 1/1000000 := by
  unfold s
  apply one_div_le_one_div_of_le (by norm_num)
  linarith [(Nat.cast_nonneg (α:=ℝ) A.m)]
def margin := after A.s (A.core++A.aux)
lemma margin_small : 0 < A.margin ∧ A.margin ≤ A.s :=
  next_bound _ _ A.spos

structure Admissible (q : ℝ) : Prop where
  left : Real.sqrt 2 - 1 < q
  right : q ≤ 1
  fine : 1000 * (A.m:ℝ) * (q - (Real.sqrt 2 - 1)) ≤ A.margin

lemma choose : ∃ q : ℚ, A.Admissible q := by
  let r := Real.sqrt 2 - 1
  have hr : r < 1 := by
    unfold r
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  let d := 1000*((A.m:ℝ)+1)
  have pd : 0 < d := by unfold d;positivity
  have e := div_pos A.margin_small.1 pd
  obtain ⟨q,h,h'⟩ := exists_rat_btwn (lt_min hr (show r < r + A.margin/d by linarith))
  obtain ⟨l,u⟩ := lt_min_iff.mp h'
  refine ⟨q,h,l.le,?_⟩
  have v := (lt_div_iff₀ pd).mp (show (q:ℝ)-r<A.margin/d by linarith)
  change 1000*(A.m:ℝ)*((q:ℝ)-r) ≤ _
  unfold d at v
  linarith
def book (q : ℝ) (h : A.Admissible q) : Input where
  m := A.m
  tests := A.core
  seen := A.aux
  s := A.s
  o := offset q
  hs := A.spos
  small := A.ssmall
  wt := by
    intro r hr
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp hr
    exact Codes.col_norm A.perm A.φ _
  tiny := by
    intro r hr
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp hr
    exact Codes.outCol_norm A.perm A.out _
  off := (offset_budget q h.left h.right).1
  budget := by
    have hh := mul_le_mul_of_nonneg_left (offset_budget q h.left h.right).2
      (Nat.cast_nonneg (α:=ℝ) A.m)
    change _ ≤ A.margin/100
    linarith [A.margin_small.1,h.fine]

def agrees (x : Word) (w : Codes.Word V C) := ∀ i < A.m, sign x i = w (A.order i)
lemma lift_word (x : Word) : ∃ w, Codes.Signs w ∧ A.agrees x w := by
  classical
  let f := fun a => Classical.choose (A.perm a).exists
  refine ⟨fun a => sign x (f a),?_,?_⟩
  · intro a;dsimp only;unfold sign;split <;> simp
  · intro i hi
    have e : f (A.order i) = i := (A.perm (A.order i)).unique
      (Classical.choose_spec (A.perm _).exists) ⟨hi,rfl⟩
    dsimp only; rw [e]

variable {q : ℝ} (h : A.Admissible q)
lemma checks {x : Word} {w : Codes.Word V C} (fit : A.agrees x w) :
    (A.book q h).good x ↔ Codes.Checks A.φ w := by
  have e (r : Codes.Row V C) :
      test (range A.m) x (Codes.col A.φ A.order r) = Codes.row A.φ w r := by
    rw [Codes.row_as_sum A.perm]
    exact sum_congr rfl fun i hi => by rw [fit i (mem_range.mp hi)]
  change (∀ r ∈ A.core, test (range A.m) x r = 0) ↔ _
  constructor
  · intro g r;rw [←e];exact g _ (List.mem_map.mpr ⟨r,A.allc r,rfl⟩)
  · intro g r hr
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hr
    rw [e];exact g a

theorem encoded_winner (p : ℕ → Plane) (U B D E : Plane) (odd : ∃ k, A.m=2*k+1) :
    let I := A.book q h
    Bars.Framework 1 I.rotations A.m p U B D E ∧
      Hull.T2 I.γ < Input.area p A.m U B D E ↔
    ∃ x u v w z b, Bars.coded 1 I.rotations A.m p U B D E x u v w z ∧
      Input.ok U B D E ∧ Codes.Model A.φ b ∧
      (A.agrees x (Codes.pack A.φ b) ∨ A.agrees x (fun a => -Codes.pack A.φ b a)) := by
  let I := A.book q h
  dsimp only
  refine (I.bar_to_area p U B D E odd).trans ?_
  constructor
  · rintro ⟨x,u,v,w,z,hp,ho,g⟩
    obtain ⟨a,ha,fit⟩ := A.lift_word x
    obtain ⟨b,hb,rfl|rfl⟩ := (Codes.orient_iff ha).mp ((A.checks h fit).mp g)
    · exact ⟨x,u,v,w,z,b,hp,ho,hb,.inl fit⟩
    · exact ⟨x,u,v,w,z,b,hp,ho,hb,.inr fit⟩
  · rintro ⟨x,u,v,w,z,b,hp,ho,hb,fit|fit⟩
    · exact ⟨x,u,v,w,z,hp,ho,(A.checks h fit).mpr (Codes.check_pack hb)⟩
    · have sg : Codes.Signs (fun a => -Codes.pack A.φ b a) := by
        intro a
        rcases (Codes.signed_pack A.φ b).1 a with e|e <;> simp [e]
      exact ⟨x,u,v,w,z,hp,ho,(A.checks h fit).mpr ((Codes.orient_iff sg).mpr
        ⟨b,hb,.inr rfl⟩)⟩

#print axioms choose
#print axioms encoded_winner
end Code

end
end SignedWalk.Circle.Radix
