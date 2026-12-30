/-
A common rational denominator for all half-rotations of a coded path.
A certificate consists of integral scaled coordinates of a unit vector.
-/
import IntegerBars

namespace SignedWalk.Circle.Radix.Size
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

open Finset
variable {a b : State} {D T : ℕ}

def Coords (D : ℕ) (a : State) : Prop :=
  IntegerBars.Integral ((D:ℝ) * a.val.1) ∧ IntegerBars.Integral ((D:ℝ) * a.val.2)

lemma Coords.height (h : Coords D a) :
    ∃ x y : ℤ, (D:ℝ) * a.val.1 = x ∧ (D:ℝ) * a.val.2 = y ∧
    x^2 + y^2 = (D:ℤ)^2 ∧ |x| ≤ (D:ℤ) ∧ |y| ≤ (D:ℤ) := by
  obtain ⟨⟨x,hx⟩,⟨y,hy⟩⟩ := h
  have eq : (x:ℝ)^2 + (y:ℝ)^2 = (D:ℝ)^2 := by
    rw [← hx, ← hy, mul_pow, mul_pow, ← mul_add, a.property, mul_one]
  have eq' : x^2 + y^2 = (D:ℤ)^2 := by exact_mod_cast eq
  refine ⟨x,y,hx,hy,eq',?_,?_⟩
  · nlinarith [sq_abs x, sq_nonneg y, (Nat.cast_nonneg (α:=ℤ) D)]
  · nlinarith [sq_abs y, sq_nonneg x, (Nat.cast_nonneg (α:=ℤ) D)]

lemma coords_one (D : ℕ) : Coords D 1 := by
  change Coords D start
  exact ⟨⟨(D:ℤ),by simp [start]⟩,⟨0,by simp [start]⟩⟩

lemma Coords.mul (h : Coords D a) (g : Coords T b) : Coords (D*T) (a*b) := by
  obtain ⟨⟨x,hx⟩,⟨y,hy⟩⟩ := h
  obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := g
  change Coords (D*T) (act a b)
  refine ⟨⟨x*u-y*v,?_⟩,⟨y*u+x*v,?_⟩⟩ <;> dsimp [act] <;> push_cast <;>
    rw [← hx, ← hy, ← hu, ← hv] <;> ring

lemma Coords.inv (h : Coords D a) : Coords D a⁻¹ := by
  obtain ⟨hx,⟨y,hy⟩⟩ := h
  change Coords D (bar a)
  exact ⟨hx,⟨-y,by simp [bar,hy]⟩⟩

lemma Coords.pow (h : Coords D a) (n : ℕ) : Coords (D^n) (a^n) := by
  induction n with
  | zero => rw [pow_zero]; exact coords_one _
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul h

lemma Coords.zpow (h : Coords D a) (n : ℤ) : Coords (D^n.natAbs) (a^n) := by
  cases n with
  | ofNat n => simpa using h.pow n
  | negSucc n => exact (h.pow (n+1)).inv

lemma Coords.bounded (h : Coords D a) {n : ℤ} {k : ℕ} (hn : n.natAbs ≤ k) :
    Coords (D^k) (a^n) := by
  have hh := (h.zpow n).mul (coords_one (D^(k-n.natAbs)))
  rwa [mul_one, ← pow_add, Nat.add_sub_of_le hn] at hh

lemma half_coords (p : ℕ) (hd : 0 < D) :
    Coords (D^2+p^2) (Radix.half ((p:ℝ)/D)) := by
  have d : 0 < (D:ℝ) := by exact_mod_cast hd
  refine ⟨⟨(D:ℤ)^2-(p:ℤ)^2,?_⟩,⟨2*(p:ℤ)*D,?_⟩⟩ <;> dsimp [Radix.half] <;>
    push_cast <;> field_simp

def Root (D : ℕ) (a : State) : Prop := ∃ x : State, Coords D x ∧ a = x*x

lemma Root.mul (h : Root D a) (g : Root T b) : Root (D*T) (a*b) := by
  obtain ⟨x,hx,rfl⟩ := h
  obtain ⟨y,hy,rfl⟩ := g
  exact ⟨x*y,hx.mul hy,mul_mul_mul_comm x x y y⟩

lemma Root.zpow (h : Root D a) {n : ℤ} (hn : n.natAbs ≤ 8) :
    Root (D^8) (a^n) := by
  obtain ⟨x,hx,rfl⟩ := h
  exact ⟨x^n,hx.bounded hn,mul_zpow x x n⟩

lemma Root.chord (h : Root D a) : IntegerBars.Integral ((D:ℝ)* Bars.chord a) := by
  obtain ⟨x,⟨_,⟨y,hy⟩⟩,rfl⟩ := h
  change IntegerBars.Integral ((D:ℝ)* Bars.chord (act x x))
  rw [Bars.half_chord]
  refine ⟨2*|y|,?_⟩
  push_cast
  rw [← hy,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) D)]
  ring

/-- Indexing starts at 0. The coefficient denominator is independent of the column. -/
def factors (D n : ℕ) := ∏ j ∈ range n, ((D*128^j)^2+1)^8
def common (D T p n : ℕ) := (T^2+p^2) * factors D n

lemma factors_next (D n : ℕ) :
    factors D (n+1) = ((D^2+1)^8)*factors (D*128) n := by
  unfold factors
  rw [prod_range_succ', mul_comm]
  simp only [pow_zero,mul_one,pow_succ',mul_assoc]

lemma common_pos (D T p n : ℕ) (ht : 0 < T) : 0 < common D T p n := by
  unfold common factors
  refine Nat.mul_pos (by positivity) ?_
  exact prod_pos fun i _ => by positivity

lemma step_root {l : List ℤ} (h : Root T a) (hd : 0 < D)
    (hl : ∀ n ∈ l, n.natAbs ≤ 8) :
    Root (T*factors D l.length) (step (1/(D:ℝ)) l a) := by
  induction l generalizing D with
  | nil => simpa [factors,step] using h
  | cons n l ih =>
    have hn := hl n (by simp)
    have ht : Root (D^2+1) (turn (1/(D:ℝ))) :=
      ⟨Radix.half (1/(D:ℝ)),by simpa using half_coords 1 hd,rfl⟩
    have r := ih (D:=D*128) (by positivity) (fun k hk => hl k (by simp [hk]))
    rw [step,List.length_cons,factors_next,mul_left_comm T,
      show 1/(D:ℝ)/128 = 1/((D*128:ℕ):ℝ) from by push_cast; field_simp]
    exact (ht.zpow hn).mul r

/-- Each complex coordinate of a half-angle has numerator bounded by its denominator. -/
lemma common_root {l : List ℤ} (p : ℕ) (ht : 0 < T) (hd : 0 < D)
    (hl : ∀ n ∈ l, n.natAbs ≤ 8) :
    Root (common D T p l.length) (step (1/(D:ℝ)) l (turn ((p:ℝ)/T))) :=
  step_root ⟨Radix.half ((p:ℝ)/T),half_coords p ht,rfl⟩ hd hl

lemma pair_bits {x y b : ℕ} (hx : x ≤ 2^b) (hy : y ≤ 2^b) :
    x^2+y^2 ≤ 2^(1+2*b) := by
  calc
    _ ≤ (2^b)^2 + (2^b)^2 := Nat.add_le_add (Nat.pow_le_pow_left hx 2)
      (Nat.pow_le_pow_left hy 2)
    _ = _ := by rw [← two_mul, ← pow_mul, mul_comm b, pow_add, pow_one]

lemma common_bits {p n b : ℕ} (hp : p ≤ T) (ht : T ≤ 2^b) (hd : D*128^n ≤ 2^b) :
    common D T p n ≤ 2^((1+2*b)*(1+8*n)) := by
  let L : ℕ := 2^(1+2*b)
  have he : T^2+p^2 ≤ L := pair_bits ht (hp.trans ht)
  have hf : factors D n ≤ ∏ _j ∈ range n, L^8 := by
    refine prod_le_prod fun i hi => Nat.pow_le_pow_left ?_ 8
    have hi' : D*128^i ≤ 2^b := (Nat.mul_le_mul_left D
      (Nat.pow_le_pow_right (by decide : 0 < (128:ℕ)) (mem_range.mp hi).le)).trans hd
    simpa using pair_bits hi' (show 1 ≤ 2^b from Nat.succ_le_of_lt (by positivity : 0 < (2:ℕ)^b))
  rw [prod_const,card_range] at hf
  unfold common
  rw [pow_mul,pow_add,pow_one,pow_mul]
  exact Nat.mul_le_mul he hf

#print axioms Coords.height
#print axioms Root.chord
#print axioms common_root
#print axioms common_bits
end
end SignedWalk.Circle.Radix.Size

