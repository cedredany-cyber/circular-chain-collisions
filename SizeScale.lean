import SizeData
import SizeFixed
namespace SignedWalk.Circle.Radix.Size
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
open IntegerBars
variable {V C W : Type} (A : Code V C W)


def Q (C E : ℕ) := C * E * (den A)^2

lemma isub {x y : ℝ} (i : Integral x) (j : Integral y) : Integral (x-y) := by
  obtain ⟨a,rfl⟩ := i
  obtain ⟨b,rfl⟩ := j
  exact ⟨a-b,by simp⟩

lemma threshold_scale (k C E : ℕ) (hC : ∀ x ∈ stock k, Integral (C*x))
    {q : ℝ} (hq : A.Admissible q) :
    Integral (↑(Q A C E) * threshold (A.book q hq) k) := by
  have ha := hC _ (show headT k ∈ stock k by simp [stock])
  have hb := hC _ (show slope k ∈ stock k by simp [stock])
  have hg : Integral ((den A:ℝ)*(A.book q hq).γ) := by
    rw [gamma];exact integral_nat _
  have x := (integral_nat E).mul (isub (ha.mul ((integral_nat (den A)).mul
    (integral_nat (den A)))) (hb.mul (hg.mul hg)))
  rw [tr,Q]
  push_cast
  convert x using 1
  ring

theorem rescale (k C E : ℕ) (hc : 0 < C) (he : 0 < E)
    (hC : ∀ x ∈ stock k, Integral (C*x))
    {q : ℝ} (hq : A.Admissible q)
    (hE : ∀ i < A.m, Integral ((E:ℝ)*Bars.chord ((A.book q hq).rotations i))) :
    Rescaled (A.book q hq) k (Q A C E) := by
  have allC (x : ℝ) (hx : x ∈ stock k) : Integral (↑(Q A C E)*x) := by
    rw [Q,Nat.cast_mul,Nat.cast_mul]
    convert ((integral_nat (den A^2)).mul ((integral_nat E).mul (hC _ hx))) using 1
    ring
  refine ⟨Nat.mul_pos (Nat.mul_pos hc he) (pow_pos (den_pos A) _),
    fun x hx => allC _ (fixed_mem k hx),fun _ _ l r => allC _ (pol k l r),?_,
    boost_threshold _ k (threshold_scale A k C E hC hq)⟩
  intro i hi
  rw [Q,Nat.cast_mul,Nat.cast_mul]
  convert (integral_nat (den A^2)).mul ((hC _ (radius_mem k)).mul (hE i hi)) using 1
  ring

def rotCost := (61+4*A.m+14*Jn A)*(1+8*Jn A)
def L (c : ℕ) := c + rotCost A + (20+A.m+7*Jn A)*2

theorem qBound {E C : ℕ} (h : E ≤ 2^rotCost A) : Q A C E ≤ 2^L A C := by
  rw [Q,L,pow_add,pow_add,pow_mul]
  exact Nat.mul_le_mul (Nat.mul_le_mul Nat.lt_two_pow_self.le h) (Nat.pow_le_pow_left (den_bound A) _)

def Fits (b : ℕ) (x : ℝ) : Prop :=
  ∃ z : ℤ, x = z ∧ 0 < z ∧ z ≤ (2:ℤ)^b

lemma fits {b : ℕ} {x : ℝ} (hi : PositiveInteger x) (hb : x ≤ (2:ℝ)^b) :
    Fits b x := by
  obtain ⟨⟨z,rfl⟩,hp⟩ := hi
  exact ⟨z,rfl,Int.cast_pos.mp hp,by exact_mod_cast hb⟩

def FitsAll (I : Input) (k u l t : ℕ) :=
  (∀ x ∈ constants, Fits (l+t+1) (u*x)) ∧
  (∀ i j : ℕ, i < j → j ≤ k → Fits (l+t+1) (u*(252 * Bars.segment ω (k-1) i j))) ∧
  (∀ i < I.m, Fits (l+t+1) (u*Bars.R₀ * Bars.chord (I.rotations i))) ∧
  Fits (l*(k+2)+t) ((u:ℝ)^(k+2) * threshold I k)

theorem fits_all (I : Input) {k u l t : ℕ} (hr : Rescaled I k u)
    (hu : u ≤ 2^l) (ht : ∀ x ∈ stock k, x ≤ (2:ℝ)^t) :
    FitsAll I k u l t := by
  have hp : (u:ℝ) ≤ 2^l := by exact_mod_cast hu
  have top (x : ℝ) (hx : x ∈ stock k) : u*x ≤ (2:ℝ)^(l+t) := by
    rw [pow_add]
    exact (mul_le_mul_of_nonneg_left (ht x hx) (Nat.cast_nonneg u)).trans
      (mul_le_mul_of_nonneg_right hp (by positivity))
  have plain (x : ℝ) (hx : x ∈ stock k) : u*x ≤ (2:ℝ)^(l+t+1) :=
    (top x hx).trans (pow_le_pow_right₀ (by norm_num) (by omega))
  obtain ⟨cf,cp,cc,ct⟩ := hr.positive
  refine ⟨fun x hx => fits (cf x hx) (plain _ (fixed_mem k hx)),
    fun i j l r => fits (cp i j l r) (plain _ (pol k l r)),?_,fits ct ?_⟩
  · intro i hi
    apply fits (cc i hi)
    rw [pow_succ]
    have hn : 0 ≤ (u:ℝ)*Bars.R₀ := mul_nonneg (Nat.cast_nonneg u) Bars.Rpos.le
    exact (mul_le_mul_of_nonneg_left (smallChord _) hn).trans
      (mul_le_mul_of_nonneg_right (top _ (radius_mem k)) (by norm_num))
  · rw [pow_add (2:ℝ) (l*(k+2)) t,pow_mul]
    have b := (upper I k).trans (ht _ (by simp [stock]))
    exact (mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ (u:ℝ)^(k+2))).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg u) hp _) (by positivity))

#print axioms rescale
#print axioms qBound
#print axioms fits_all

end
end SignedWalk.Circle.Radix.Size
