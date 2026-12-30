import SizeData
namespace SignedWalk.Circle.Radix.Size.Work
set_option autoImplicit false
set_option maxHeartbeats 2600000

/-- Shift and add on unsigned magnitudes. Charge for scanning and adding
in a double-width register at every round, including zero bits. -/
def shiftAdd (a : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, _ => (0,0)
  | n+1, b =>
    let r := shiftAdd a n (b/2)
    (2*r.1 + (if b%2=0 then 0 else a),r.2+1)
theorem multiply (a b w : ℕ) (hb : b < 2^w) :
    (shiftAdd a w b).1 = a*b ∧ (shiftAdd a w b).2 = w := by
  induction w generalizing b with
  | zero =>
    have : b = 0 := by rw [pow_zero] at hb;omega
    simp [this,shiftAdd]
  | succ w ih =>
    rw [pow_succ] at hb
    obtain ⟨h,t⟩ := ih (b/2) (by omega)
    simp only [shiftAdd,t,h]
    refine ⟨?_,trivial⟩
    split
    · have he : b = 2*(b/2) := by omega
      conv_rhs => rw [he]
      ring
    · have he : b = 2*(b/2)+1 := by omega
      conv_rhs => rw [he]
      ring

/-- One step reserves a scan of 16(w+1) bit positions for each round,
plus one scan for the sign and I/O. Non-products use the same tariff. -/
def tariff (w : ℕ) := 16*(w+1)^2
theorem tariff_spec {a b w : ℕ} (ha : a < 2^w) (hb : b < 2^w) :
    let r := shiftAdd a w b
    r.1 = a*b ∧ r.1 < 2^(2*w) ∧ (r.2+1)*(16*(w+1)) = tariff w := by
  obtain ⟨h,t⟩ := multiply a b w hb
  refine ⟨h,?_,?_⟩
  · rw [h,two_mul,pow_add]; exact Nat.mul_lt_mul_of_lt_of_lt ha hb
  · rw [t,tariff];ring

inductive Op where
  | lit (z : ℤ)
  | sub (a b : Op)
  | mul (a b : Op)
namespace Op
def val : Op → ℤ
  | lit z => z
  | sub a b => val a - val b
  | mul a b => val a * val b
def trace : Op → List ℤ
  | lit z => [z]
  | sub a b => val (sub a b)::(trace a ++ trace b)
  | mul a b => val (mul a b)::(trace a ++ trace b)
def nodes : Op → ℕ
  | lit _ => 1
  | mul a b | sub a b => a.nodes+b.nodes+1
def loads (w : ℕ) : Op → Prop
  | lit z => |z| ≤ 2^w
  | mul a b | sub a b => loads w a ∧ loads w b
lemma len (x : Op) : x.trace.length = x.nodes := by
  induction x <;> simp_all [trace,nodes]
lemma self (x : Op) : x.val ∈ x.trace := by cases x <;> simp [trace,val]
theorem bound (x : Op) (w : ℕ) (h : loads w x) :
    ∀ z ∈ x.trace, |z| ≤ 2^((w+1)*x.nodes) := by
  induction x with
  | lit z =>
    intro y hy
    simp [trace] at hy
    subst y
    simp only [nodes,mul_one]
    exact (show |z| ≤ 2^w from h).trans (pow_le_pow_right₀ (by decide) (by omega))
  | sub a b ha hb | mul a b ha hb =>
    have la := ha h.1
    have lb := hb h.2
    have f := la a.val a.self
    have g := lb b.val b.self
    intro z hz
    simp only [trace,List.mem_cons,List.mem_append] at hz
    rw [nodes]
    rcases hz with rfl|hz|hz
    · have u : (w+1)*(a.nodes+b.nodes+1) =
          (w+1)*a.nodes+(w+1)*b.nodes+1+w := by ring
      rw [u]
      refine le_trans ?_ (pow_le_pow_right₀ (by decide) (Nat.le_add_right _ _))
      first
      | rw [val,abs_mul,pow_succ,pow_add]
        have e := mul_le_mul f g (abs_nonneg _) (by positivity)
        exact e.trans (by linarith [show (0:ℤ) ≤
          2^((w+1)*a.nodes)*2^((w+1)*b.nodes) from by positivity])
      | rw [val,pow_succ]
        apply le_trans (abs_sub _ _)
        rw [mul_two]
        exact add_le_add (f.trans (pow_le_pow_right₀ (by decide) (by omega)))
          (g.trans (pow_le_pow_right₀ (by decide) (by omega)))
    · exact (la z hz).trans (pow_le_pow_right₀ (by decide) (Nat.mul_le_mul_left _ (by omega)))
    · exact (lb z hz).trans (pow_le_pow_right₀ (by decide) (Nat.mul_le_mul_left _ (by omega)))

def rep (x : Op) : ℕ → Op
  | 0 => lit 1
  | n+1 => mul (rep x n) x
lemma rep_eval (x : Op) (n : ℕ) : (x.rep n).val = x.val^n := by
  induction n <;> simp_all [rep,val,pow_succ]
lemma rep_count (x : Op) (n : ℕ) : (x.rep n).nodes = 1+n*(x.nodes+1) := by
  induction n <;> simp_all [rep,nodes]; ring
lemma rep_load {x : Op} {w : ℕ} (h : loads w x) (n : ℕ) : loads w (x.rep n) := by
  induction n with
  | zero => simp [rep,loads,one_le_pow₀]
  | succ n ih => exact ⟨ih,h⟩
end Op
#print axioms tariff_spec
#print axioms Op.bound
#print axioms Op.len

end SignedWalk.Circle.Radix.Size.Work

