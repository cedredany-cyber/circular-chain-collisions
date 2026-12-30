import PathProof
import Bars
import HullLift
namespace SignedWalk.Circle.Radix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

open Finset
namespace Input
variable (I : Input)
lemma components {e : State} (h : δ e < 1/10000) :
    |e.val.2| ≤ 1/10000 ∧ 999/1000 < e.val.1 ∧ e.val.1 ≤ 1 := by
  refine ⟨(coord _).trans h.le,?_,(segment _ (by linarith : δ e ≤ 1)).2⟩
  nlinarith [sq e,nonneg e]

lemma strip_pos (j e : State) (a : axis j) (h : δ e < 1/10000) :
    Hull.strip (Bars.embed Bars.R₀ (act J (act j e))) := by
  have y := components h
  have hc : |e.val.1| ≤ 1 := by rw [abs_of_pos (by linarith [y.2.1])];exact y.2.2
  have hx : |e.val.2| ≤ 1/10000 := y.1
  have eq := j.property
  have ax : |j.val.1| = 1 ∨ |j.val.2| = 1 := by
    rcases mul_eq_zero.mp a with h|h
    · right; rw [h] at eq; nlinarith [abs_nonneg j.val.2,sq_abs j.val.2]
    · left; rw [h] at eq; nlinarith [abs_nonneg j.val.1,sq_abs j.val.1]
  unfold Hull.strip
  simp only [Bars.embed,Bars.scale,act,J,zero_mul,one_mul,zero_sub]
  rcases mul_eq_zero.mp a with z|z
  · have u : |j.val.2| = 1 := ax.resolve_left (by simp [z])
    right
    simp only [z,zero_mul,add_zero,zero_sub,abs_mul,abs_neg,u,one_mul,
      abs_of_pos Bars.Rpos]
    unfold Bars.R₀ Bars.a Bars.H Bars.c
    constructor <;> linarith
  · have u : |j.val.1| = 1 := ax.resolve_right (by simp [z])
    left
    simp only [z,zero_mul,add_zero,zero_add,sub_zero,abs_mul,abs_neg,u,one_mul,
      abs_of_pos Bars.Rpos]
    unfold Bars.R₀ Bars.a Bars.H Bars.c
    constructor <;> linarith

def points (p : ℕ → Plane) (m : ℕ) (q : Plane) := ∃ i ≤ m, q = p i
lemma strips (x : Word) (p : ℕ → Plane)
    (hp : ∀ i ≤ I.m, p i = Bars.embed Bars.R₀ (act J (walk I.model x i))) :
    ∀ q, points p I.m q → Hull.strip q := by
  rintro _ ⟨i,hi,rfl⟩
  rw [hp i hi,I.path]
  apply strip_pos
  · unfold model; rw [ideal_power]; exact axis_pow _
  · exact I.small_error x (range_mono hi)

lemma last_abs (j e : State) (z : Bool) (hj : j.val.1 = 0)
    (he : δ e < 1/10000) :
    let D := Bars.embed Bars.b (Bars.quarter (act J (act j e)) z)
    |D.1| ≤ 1 ∧ |D.2| = Hull.b*e.val.1 := by
  have hj' : |j.val.2| = 1 := by
    have eq := j.property
    rw [hj] at eq
    nlinarith [sq_abs j.val.2,abs_nonneg j.val.2]
  obtain ⟨a,b,c⟩ := components he
  have hc : |e.val.1| = e.val.1 := abs_of_pos (by linarith)
  cases z <;> simp [Bars.embed,Bars.scale,Bars.quarter,act,sense,bar,J,hj,
    abs_mul,hj',abs_of_pos Bars.bpos,hc] <;> norm_num [Bars.b,Bars.H,Bars.c,Hull.b] <;> linarith

lemma radius_gap : Hull.b * I.γ ^ 2 < 8 := by
  have u := next_bound I.tests I.s I.hs
  unfold Hull.b γ
  have l : after I.s I.tests ≤ 1/1000000 := u.2.trans I.small
  nlinarith only [l,u.1]

def area (p : ℕ → Plane) (m : ℕ) (A B C D : Plane) :=
  Hull.area (Hull.vertices A.1 B.1 C.2 D.1 D.2 (points p m))

def ok (A B C D : Plane) := Hull.favourable A.1 B.1 C.2 D.2
theorem coded_area (p : ℕ → Plane) (A B C D : Plane) (x : Word) (u v w z : Bool)
    (odd : ∃ k, I.m = 2*k+1)
    (h : Bars.coded 1 I.rotations I.m p A B C D x u v w z) :
    Hull.T2 I.γ < area p I.m A B C D ↔ ok A B C D ∧ I.good x := by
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
  unfold area ok
  rw [hd,← I.predicate]
  exact Hull.selection hA hB hC aux.1 aux.2 g ht.2.2 (I.strips x p hp) I.radius_gap

theorem bar_to_area (p : ℕ → Plane) (A B C D : Plane)
    (odd : ∃ k, I.m = 2*k+1) :
    Bars.Framework 1 I.rotations I.m p A B C D ∧ Hull.T2 I.γ < area p I.m A B C D ↔
    ∃ x u v w z, Bars.coded 1 I.rotations I.m p A B C D x u v w z ∧
      ok A B C D ∧ I.good x := by
  rw [Bars.framework_iff (by norm_num)]
  constructor
  · rintro ⟨⟨x,u,v,w,z,h⟩,gt⟩
    exact ⟨x,u,v,w,z,h,(I.coded_area _ _ _ _ _ _ _ _ _ _ odd h).mp gt⟩
  · rintro ⟨x,u,v,w,z,h,r⟩
    exact ⟨⟨x,u,v,w,z,h⟩,(I.coded_area _ _ _ _ _ _ _ _ _ _ odd h).mpr r⟩
#print axioms strips
#print axioms last_abs
#print axioms bar_to_area
end Input

end
end SignedWalk.Circle.Radix
