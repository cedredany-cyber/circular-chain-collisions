/-
A row acts by eight complex products. Missing copies are padded with
the real scalar d, with the same denominator d. Sign selection and padding
depend only on the already supplied coefficient in [-8,8].
-/
import ProdCost
namespace SignedWalk.Circle.Radix.Size.ProdCost
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {D T : ℕ} {a : State} {p : Triple}

def negGate (p : Triple) : Gate := ⟨.sub,0,p.y⟩

def conjugate (p : Triple) : Triple := ⟨p.x,(negGate p).out,p.d⟩

def pad (p : Triple) : Triple := ⟨p.d,0,p.d⟩

lemma Triple.Rep.conj (h : p.Rep a D) : (conjugate p).Rep a⁻¹ D := by
  change (conjugate p).Rep (bar a) D
  refine ⟨h.1,h.2.1,h.2.2.1,?_⟩
  simp [conjugate,negGate,Gate.out,bar,h.2.2.2]

lemma Triple.Rep.pad (h : p.Rep a D) : (ProdCost.pad p).Rep 1 D := by
  change (ProdCost.pad p).Rep start D
  exact ⟨h.1,h.2.1,by simp [ProdCost.pad,start,h.2.1],by simp [ProdCost.pad,start]⟩

lemma Triple.Rep.neg (h : p.Rep a D) : (negGate p).fits D := by
  exact ⟨by simp [negGate],h.limits.2.1,h.conj.limits.2.1⟩

def one : Batch := ⟨⟨1,0,1⟩,[]⟩

lemma valid_one : one.Valid 1 1 := by
  change one.Valid start 1
  exact ⟨⟨by decide,by simp [one],by simp [one,start],by simp [one,start]⟩,safe_nil _⟩

def padded (p : Triple) (m : ℕ) : ℕ → Batch
  | 0 => one
  | k+1 => Batch.merge ⟨if k < m then p else pad p, []⟩ (padded p m k)

lemma padded_valid (h : p.Rep a D) (m k : ℕ) :
    (padded p m k).Valid (a^(min m k)) (D^k) := by
  induction k with
  | zero => simpa [padded] using valid_one
  | succ k ih =>
    rw [padded,pow_succ' D]
    by_cases hk : k < m
    · rw [ite_eq_left hk, min_eq_right hk]
      rw [min_eq_right hk.le] at ih
      rw [pow_succ']
      exact Batch.Valid.merge ⟨h,safe_nil _⟩ ih
    · have h' := le_of_not_gt hk
      rw [ite_eq_right hk,min_eq_left (by omega : m ≤ k+1)]
      rw [min_eq_left h'] at ih
      have hh := Batch.Valid.merge (u:=⟨pad p,[]⟩) ⟨h.pad,safe_nil _⟩ ih
      rwa [one_mul] at hh

lemma padded_length (p : Triple) (m k : ℕ) :
    (padded p m k).rev.length = 7*k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [padded,merge_length,ih,List.length_nil]
    omega

def selected (p : Triple) (n : ℤ) := if n < 0 then conjugate p else p

noncomputable def direction (a : State) (n : ℤ) := if n < 0 then a⁻¹ else a

lemma select_rep (h : p.Rep a D) (n : ℤ) :
    (selected p n).Rep (direction a n) D := by
  by_cases hn : n < 0
  · simpa only [selected,direction,ite_eq_left hn] using h.conj
  · simpa only [selected,direction,ite_eq_right hn] using h

lemma apply_sign (a : State) (n : ℤ) : direction a n ^ n.natAbs = a^n := by
  cases n with
  | ofNat n => simp [direction]
  | negSucc n =>
    rw [direction,ite_eq_left (by omega)]
    change (a⁻¹)^(n+1 : ℕ) = (a^(n+1 : ℕ))⁻¹
    rw [inv_pow]

def row (D : ℕ) (n : ℤ) : Batch :=
  let t := seed D 1
  let z := padded (selected t.v n) n.natAbs 8
  ⟨z.v,z.rev ++ (negGate t.v :: t.rev)⟩

theorem row_valid (hd : 0 < D) {n : ℤ} (hn : n.natAbs ≤ 8) :
    (row D n).Valid ((Radix.half (1/(D:ℝ)))^n) ((D^2+1)^8) := by
  have h : (seed D 1).Valid (Radix.half (1/(D:ℝ))) (D^2+1) := by
    simpa using seed_valid 1 hd
  have hv := padded_valid (select_rep h.1 n) n.natAbs 8
  rw [min_eq_left hn,apply_sign] at hv
  have le : D^2+1 ≤ (D^2+1)^8 := by
    simpa only [pow_one] using Nat.pow_le_pow_right (show 0 < D^2+1 by positivity)
      (by decide : 1 ≤ 8)
  exact ⟨hv.1,hv.2.join ((Safe.cons h.1.neg h.2).inc le)⟩

lemma row_length (D : ℕ) (n : ℤ) : (row D n).rev.length = 63 := by
  simp only [row,List.length_append,padded_length,List.length_cons]
  rfl

#print axioms row_valid
#print axioms row_length
end SignedWalk.Circle.Radix.Size.ProdCost

