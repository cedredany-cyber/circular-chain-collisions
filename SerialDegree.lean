import SerialGraph
import SizeBound

/-!
Physical data and bit lengths for the same all-orders instance as the
classification theorem. This is a size statement for the binary output.
It does not charge arithmetic work or implement a graph search.
-/
namespace SignedWalk.Circle.Radix.Serial
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
open Codes.Graph IntegerBars

def poly (k c t N h : ℕ) :=
  graphCost k (Census.steps N h) (Size.poly N h c) t


/- An explicit univariate bound at fixed k,c,t. -/
def magnitude (N h : ℕ) := 1+N+h
def scaleFactor (c : ℕ) := c + (61+4*80+14*80)*(1+8*80) + (20+80+7*80)*2
def factor (k c t : ℕ) := budget (k+2) (k+86) 80 ((k+2)*(k+86)) (scaleFactor c) t

lemma counts_bound (N h : ℕ) :
    Census.steps N h ≤ 80*magnitude N h ^ 2 ∧
    Census.forms N h ≤ 80*magnitude N h ^ 2 := by
  unfold Census.steps Census.forms Census.cells Census.clauses Census.vis magnitude
  constructor <;> nlinarith only [Nat.zero_le N, Nat.zero_le h, Nat.zero_le (N*h),
    Nat.zero_le (N^2), Nat.zero_le (h^2)]

lemma exponent_bound (N h c : ℕ) :
    Size.poly N h c ≤ scaleFactor c * magnitude N h ^ 4 := by
  let u := magnitude N h
  let m := Census.steps N h
  let j := Census.forms N h
  have hh : m ≤ 80*u^2 ∧ j ≤ 80*u^2 := counts_bound _ _
  have h1 : 0 < u := by unfold u magnitude; omega
  have h2 : 1 ≤ u^2 := Nat.pow_pos h1
  have h4 : u^2 ≤ u^4 := Nat.pow_le_pow_right h1 (by decide)
  have hc : c ≤ c*u^4 := Nat.le_mul_of_pos_right c (Nat.pow_pos h1)
  have ha : 61+4*m+14*j ≤ (61+4*80+14*80)*u^2 := by omega
  have hb : 1+8*j ≤ (1+8*80)*u^2 := by omega
  have he : (20+m+7*j)*2 ≤ (20+80+7*80)*2*u^4 := by omega
  exact (Nat.add_le_add (Nat.add_le_add hc (Nat.mul_le_mul ha hb)) he).trans
    (by change _ ≤ scaleFactor c * u^4; unfold scaleFactor; exact le_of_eq (by ring))

private lemma bump {a A u v : ℕ} (h : a ≤ A*u) (hu : u ≤ v) : a ≤ A*v :=
  h.trans (Nat.mul_le_mul_left A hu)

private lemma fixed (a : ℕ) {u : ℕ} (h : 0 < u) : a ≤ a*u :=
  Nat.le_mul_of_pos_right a h

private lemma plus {a b A B u : ℕ} (h : a ≤ A*u) (j : b ≤ B*u) :
    a+b ≤ (A+B)*u := by rw [Nat.add_mul]; exact Nat.add_le_add h j

private lemma times {a A u : ℕ} (h : a ≤ A*u) (b : ℕ) :
    a*b ≤ (A*b)*u := by rw [Nat.mul_right_comm A]; exact Nat.mul_le_mul_right _ h

private lemma byConst (b : ℕ) {a A u : ℕ} (h : a ≤ A*u) :
    b*a ≤ (b*A)*u := by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ h

/-- The complete bit string is bounded by an explicit constant depending
only on the fixed dimension data, times (1+N+h)^6. -/
theorem degree_six (k c t N h : ℕ) :
    poly k c t N h ≤ factor k c t * magnitude N h ^ 6 := by
  let u := magnitude N h
  let m := Census.steps N h
  let L := Size.poly N h c
  let d := k+2
  let v := k+m+6
  let v₀ := k+86
  let L₀ := scaleFactor c
  have h1 : 0 < u := by unfold u magnitude; omega
  have h2 : 0 < u^2 := Nat.pow_pos h1
  have h4 : 0 < u^4 := Nat.pow_pos h1
  have h6 : 0 < u^6 := Nat.pow_pos h1
  have h24 : u^2 ≤ u^4 := Nat.pow_le_pow_right h1 (by decide)
  have h26 : u^2 ≤ u^6 := Nat.pow_le_pow_right h1 (by decide)
  have h46 : u^4 ≤ u^6 := Nat.pow_le_pow_right h1 (by decide)
  have hm : m ≤ 80*u^2 := (counts_bound N h).1
  have hv : v ≤ v₀*u^2 := by
    change k+m+6 ≤ (k+86)*u^2
    rw [Nat.add_mul]
    have := fixed k h2
    omega
  have hl : L ≤ L₀*u^4 := exponent_bound N h c
  have hn := byConst d hv
  have ec : edgeCost v (L+t+1) ≤ edgeCost v₀ (L₀+t+1)*u^4 :=
    plus (byConst 2 (plus (plus (bump hv h24) (bump hv h24))
      (plus (plus (plus hl (fixed _ h4)) (fixed _ h4)) (fixed _ h4)))) (fixed _ h4)
  have table_bits : d*v*edgeCost v (L+t+1) ≤ d*v₀*edgeCost v₀ (L₀+t+1)*u^6 :=
    (Nat.mul_le_mul hn ec).trans (le_of_eq (by ring))
  have base := plus (plus (fixed d h6) (bump hv h26)) (bump hm h26)
  have scale := plus (bump hl h46) (fixed 1 h6)
  have threshold := plus (plus (times (bump hl h46) d) (fixed t h6)) (fixed 1 h6)
  have data := plus (plus (plus base scale) threshold) (bump hn h26)
  have header := plus (byConst 2 data) (fixed 6 h6)
  change _ ≤ budget d v₀ 80 (d*v₀) L₀ t * u^6
  unfold budget
  rw [Nat.add_mul]
  exact Nat.add_le_add header table_bits

#print axioms degree_six

end
end SignedWalk.Circle.Radix.Serial

