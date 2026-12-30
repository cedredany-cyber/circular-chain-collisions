/-
Two lists avoid repeatedly traversing the tail trace. The forward list
contains the powers-of-128 updates, the reverse list the integer products.
Reversal at output gives an ordinary chronological list of gates.
-/
import ProdCostRow
namespace SignedWalk.Circle.Radix.Size.ProdCost
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {D T p : ℕ} {l : List ℤ}

structure Stage where
  ups : List Gate
  calcRev : Batch
deriving Repr, DecidableEq

def grow (D : ℕ) : Gate := ⟨.mul,D,128⟩

lemma grow_eq (D : ℕ) : (grow D).out.toNat = D*128 := by
  simp [grow, Gate.out, Int.toNat_mul]

lemma grow_fits (h : 128 ≤ D) : (grow D).fits ((D^2+1)^8) := by
  have hh : D*128 ≤ D^2+1 := by rw [pow_two]; nlinarith
  have hs : D^2+1 ≤ (D^2+1)^8 := by
    simpa only [pow_one] using Nat.pow_le_pow_right (show 0 < D^2+1 by positivity)
      (by decide : 1 ≤ 8)
  have he := hh.trans hs
  have hv : D ≤ (D^2+1)^8 := by
    exact (Nat.le_mul_of_pos_right D (by decide : 0 < (128:ℕ))).trans he
  have hl : 128 ≤ (D^2+1)^8 := h.trans hv
  simp only [Gate.fits,grow,Gate.out,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℤ) D),
    abs_of_nonneg (by decide : 0 ≤ (128:ℤ))]
  exact ⟨by exact_mod_cast hv,by exact_mod_cast hl,by exact_mod_cast he⟩

def compute (T p : ℕ) : ℕ → List ℤ → Stage
  | _, [] => ⟨[],seed T p⟩
  | D, n::l =>
    let g := grow D
    let r := compute T p g.out.toNat l
    ⟨g :: r.ups, (row D n).merge r.calcRev⟩

theorem lengths (D T p : ℕ) (l : List ℤ) :
    (compute T p D l).ups.length = l.length ∧
    (compute T p D l).calcRev.rev.length = 70*l.length+6 := by
  induction l generalizing D with
  | nil => exact ⟨rfl,rfl⟩
  | cons n l ih =>
    obtain ⟨h,k⟩ := ih (grow D).out.toNat
    simp only [compute,List.length_cons,merge_length,row_length,h,k]
    constructor
    · trivial
    · ring

def Stage.Valid (r : Stage) (a : State) (d : ℕ) : Prop :=
  Safe r.ups d ∧ ∃ x : State, r.calcRev.Valid x d ∧ a=x*x

lemma stage_valid (ht : 0 < T) (hd : 128 ≤ D)
    (hl : ∀ n ∈ l, n.natAbs ≤ 8) :
    (compute T p D l).Valid (step (1/(D:ℝ)) l (turn ((p:ℝ)/T)))
      (common D T p l.length) := by
  induction l generalizing D with
  | nil =>
    rw [show common D T p ([] : List ℤ).length = T^2+p^2 by simp [common,factors]]
    exact ⟨safe_nil _,Radix.half ((p:ℝ)/T),seed_valid p ht,rfl⟩
  | cons n l ih =>
    have hdn : 0 < D := by omega
    have hg : 128 ≤ D*128 := Nat.le_mul_of_pos_left 128 hdn
    obtain ⟨htail,z,hz,eq⟩ := ih hg (fun k hk => hl k (by simp [hk]))
    have hr := row_valid hdn (hl n (by simp))
    have hm := hr.merge hz
    have he : common D T p (n::l).length =
        (D^2+1)^8 * common (D*128) T p l.length := by
      rw [common,common,List.length_cons,factors_next,mul_left_comm]
    have hgs := (Safe.cons (grow_fits hd) (safe_nil _)).inc
      (Nat.le_mul_of_pos_right _ hz.1.1)
    have hts := htail.inc (Nat.le_mul_of_pos_left _ hr.1.1)
    rw [compute,grow_eq,he]
    refine ⟨hgs.join hts,_,hm,?_⟩
    rw [step,show 1/(D:ℝ)/128 = 1/((D*128:ℕ):ℝ) from by push_cast; field_simp,eq,
      turn,mul_zpow]
    exact mul_mul_mul_comm _ _ _ _

#print axioms lengths
#print axioms stage_valid
end SignedWalk.Circle.Radix.Size.ProdCost

