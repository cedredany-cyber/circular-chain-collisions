import SizeData
namespace SignedWalk.Circle.Radix.Size.Work
set_option autoImplicit false
set_option maxHeartbeats 2600000

/-- Descending bit trial. Each recorded pivot is added to the current
lower bound and squared once. A one-bit mask is shifted right per trial. -/
def search (x : ℕ) : ℕ → ℕ → ℕ × List ℕ
  | 0, a => (a,[])
  | n+1, a =>
    let b := a + 2^n
    let r := search x n (if b*b ≤ x then b else a)
    (r.1,b :: r.2)

theorem trials (x n a : ℕ) (lo : a*a ≤ x) (hi : x < (a+2^n)*(a+2^n)) :
    let r := search x n a
    r.1*r.1 ≤ x ∧ x < (r.1+1)*(r.1+1) ∧ r.2.length = n ∧
    ∀ b ∈ r.2, b < a+2^n := by
  induction n generalizing a with
  | zero => simpa [search] using And.intro lo hi
  | succ n ih =>
    let b := a + 2^n
    let v := if b*b ≤ x then b else a
    have e : a + 2^(n+1) = b + 2^n := by rw [pow_succ]; unfold b;omega
    have h : v*v ≤ x ∧ x < (v+2^n)*(v+2^n) := by
      unfold v
      split
      · rw [e] at hi;exact ⟨by assumption,hi⟩
      · exact ⟨lo,lt_of_not_ge (by assumption)⟩
    obtain ⟨l,u,t,g⟩ := ih v h.1 h.2
    change (search x n v).1 * (search x n v).1 ≤ x ∧
      x < ((search x n v).1+1)*((search x n v).1+1) ∧
      (b::(search x n v).2).length=n+1 ∧ ∀ z ∈ b::(search x n v).2, z < a+2^(n+1)
    refine ⟨l,u,by rw [List.length_cons,t],?_⟩
    rw [e]
    intro z hz
    rcases List.mem_cons.mp hz with rfl|hz
    · exact Nat.lt_add_of_pos_right (by positivity)
    · have h' : v ≤ b := by unfold v;split <;> simp [b]
      exact lt_of_lt_of_le (g z hz) (Nat.add_le_add_right h' _)

def width (m j : ℕ) := 31+2*m+7*j
def pivots (D w : ℕ) := search (2*D*D) w 0
def pick (D w : ℕ) := (pivots D w).1 - D + 1

theorem correct (D b : ℕ) (hd : D ≤ 2^b) :
    let r := pivots D (b+1)
    pick D (b+1) = ⌊(D:ℝ)*(Real.sqrt 2-1)⌋₊+1 ∧
    r.2.length = b+1 ∧ 2*D*D < 2^(2*(b+1)) ∧ ∀ a ∈ r.2, a*a < 2^(2*(b+1)) := by
  have hn : 2*D*D < (0+2^(b+1))*(0+2^(b+1)) := by
    rw [Nat.zero_add,pow_succ]
    have hn' : 0 < (2:ℕ)^b := by positivity
    nlinarith
  obtain ⟨hl,hu,hlen,hb⟩ := trials _ (b+1) 0 (by simp) hn
  let a := (pivots D (b+1)).1
  change a*a ≤ 2*D*D at hl
  change 2*D*D < (a+1)*(a+1) at hu
  have hd' : D ≤ a := by by_contra! h;nlinarith
  have low : (a:ℝ)*a ≤ 2*(D:ℝ)*D := by exact_mod_cast hl
  have high : 2*(D:ℝ)*D < (a+1:ℝ)*(a+1) := by exact_mod_cast hu
  have sq : ((D:ℝ)*Real.sqrt 2)^2 = 2*D*D := by
    rw [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)];ring
  have pos : 0 ≤ (D:ℝ)*Real.sqrt 2 := by positivity
  have al : (a:ℝ) ≤ D*Real.sqrt 2 := by nlinarith
  have au : (D:ℝ)*Real.sqrt 2 < (a:ℝ)+1 := by nlinarith
  have f : ⌊(D:ℝ)*(Real.sqrt 2-1)⌋₊ = a-D := by
    apply Nat.floor_eq_iff (by nlinarith [show (D:ℝ) ≤ a by exact_mod_cast hd'])
      |>.mpr
    rw [Nat.cast_sub hd'];constructor <;> linarith
  rw [show 2*(b+1)=(b+1)+(b+1) by omega,pow_add]
  rw [Nat.zero_add] at hn
  refine ⟨by rw [f];rfl,hlen,hn,?_⟩
  intro z hz
  have hi := hb z hz
  rw [Nat.zero_add] at hi
  exact Nat.mul_lt_mul_of_lt_of_lt hi hi

#print axioms trials
#print axioms correct

end SignedWalk.Circle.Radix.Size.Work

