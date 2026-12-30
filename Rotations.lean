/- Rational rotations and first-order separation, in unit coordinates. -/
import Circle
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

namespace SignedWalk.Circle.Radix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
scoped instance circleGroup : CommGroup State where
  one := start
  mul := act
  inv := bar
  mul_assoc := by intro a b c; change act (act a b) c = act a (act b c); apply Subtype.ext; apply Prod.ext <;> dsimp [act] <;> ring
  one_mul := by intro a; change act start a = a; apply Subtype.ext; simp [start,act]
  mul_one := by intro a; change act a start = a; rw [op]; apply Subtype.ext; simp [start,act]
  inv_mul_cancel := by
    intro a
    change act (bar a) a = start
    apply Subtype.ext
    apply Prod.ext <;> dsimp [act,bar,start]
    · linarith [a.property]
    · ring
  mul_comm := op

def δ (a : State) := ds a start
lemma nonneg (a : State) : 0 ≤ δ a := pos _ _
@[simp] lemma δone : δ 1 = 0 := ambient.self _
lemma sq (a : State) : δ a ^2 = 2 - 2*a.val.1 := by
  unfold δ ds
  rw [square]
  dsimp [start]
  linarith [a.property]
lemma zero (a : State) : δ a = 0 ↔ a = 1 := by
  constructor
  · intro h
    have e : a.val.1 = 1 := by nlinarith [sq a]
    have f : a.val.2 = 0 := by nlinarith [a.property]
    apply Subtype.ext
    exact Prod.ext e f
  · rintro rfl; exact δone
lemma δinv (a : State) : δ a⁻¹ = δ a := by
  change ds (bar a) (bar start) = ds a start
  exact reflected _ _
lemma move (a b : State) : ds (a*b) b = δ a := by
  have h := iso b a start
  change ds (b*a) (b*1) = δ a at h
  rwa [mul_one,mul_comm b a] at h
lemma sub (a b : State) : δ (a*b) ≤ δ a + δ b := by
  rw [← move a b]
  exact triangle _ _ _
lemma rev (a b : State) : δ a ≤ δ (a*b) + δ b := by
  simpa [mul_assoc,δinv] using sub (a*b) b⁻¹
lemma nat_bound (a : State) (n : ℕ) : δ (a^n) ≤ (n:ℝ)*δ a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,Nat.cast_succ,add_mul,one_mul]
    exact (sub _ _).trans (add_le_add_left ih _)
lemma nat_length (a : State) (n : ℤ) : δ (a^n) = δ (a^n.natAbs) := by
  cases n with
  | ofNat n => simp
  | negSucc n => change δ ((a^(n+1 : ℕ))⁻¹) = δ (a^(n+1 : ℕ)); apply δinv
lemma int_bound (a : State) (n : ℤ) : δ (a^n) ≤ (n.natAbs:ℝ)*δ a := by
  rw [nat_length]; exact nat_bound a _
lemma coord (a : State) : |a.val.2| ≤ δ a := by
  have h : δ a ^ 2 = (a.val.1-1)^2+a.val.2^2 := by
    unfold δ ds
    rw [square]
    simp [start]
  nlinarith [sq_abs a.val.2, sq_nonneg (a.val.1-1),nonneg a]
lemma segment (a : State) (h : δ a ≤ 1) : 0 ≤ a.val.1 ∧ a.val.1 ≤ 1 := by
  constructor <;> nlinarith [sq a, nonneg a]
lemma noWrap (a : State) (n : ℕ) (small : (n:ℝ)*δ a ≤ 1) :
    0 ≤ (a^n).val.2*a.val.2 ∧ (0 < n → δ a ≤ δ (a^n)) := by
  induction n with
  | zero =>
    rw [pow_zero]
    change 0 ≤ (0:ℝ)*a.val.2 ∧ _
    simp
  | succ n ih =>
    rw [Nat.cast_succ, add_mul,one_mul] at small
    have s : (n:ℝ)*δ a ≤ 1 := by linarith [nonneg a]
    have t : δ a ≤ 1 := by linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (nonneg a)]
    obtain ⟨x,y⟩ := segment (a^n) ((nat_bound a n).trans s)
    obtain ⟨z,_⟩ := segment a t
    have hn := (ih s).1
    rw [pow_succ]
    constructor
    · change 0 ≤ ((a^n).val.2*a.val.1+(a^n).val.1*a.val.2)*a.val.2
      linarith only [mul_nonneg hn z,mul_nonneg x (sq_nonneg a.val.2)]
    · intro _
      have u : (a^n*a).val.1 ≤ a.val.1 := by
        change (a^n).val.1*a.val.1-(a^n).val.2*a.val.2 ≤ _
        nlinarith
      nlinarith [sq (a^n*a),sq a,nonneg (a^n*a)]
lemma lower (a : State) (n : ℤ) (ne : n ≠ 0) (small : (n.natAbs:ℝ)*δ a ≤ 1) :
    δ a ≤ δ (a^n) := by
  rw [nat_length]
  exact (noWrap a _ small).2 (by omega)

def half (s : ℝ) : State :=
  ⟨((1-s^2)/(1+s^2),2*s/(1+s^2)),by
    dsimp
    have h : 0 < 1+s^2 := by positivity
    field_simp
    ring⟩
def turn (s : ℝ) : State := half s * half s
lemma length (s : ℝ) : δ (turn s) = 2*|2*s/(1+s^2)| := by
  have e := pair (half s) start
  change ds start (half s * (half s * 1)) = _ at e
  rw [mul_one] at e
  exact (symm _ _).trans e
lemma turnBounds (s : ℝ) (h : 0 < s) (h' : s ≤ 1) :
    2*s ≤ δ (turn s) ∧ δ (turn s) ≤ 4*s := by
  rw [length,abs_of_pos (by positivity)]
  have t : 0 < 1+s^2 := by positivity
  constructor
  · field_simp
    nlinarith
  · field_simp
    nlinarith [sq_nonneg s]
#print axioms lower
#print axioms turnBounds
end
end SignedWalk.Circle.Radix
