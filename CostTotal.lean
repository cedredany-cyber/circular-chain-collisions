import CostGenerate
import SerialGraph
import ProdCostRows
namespace SignedWalk.Circle.Radix.Size.Work
set_option autoImplicit false
set_option maxHeartbeats 2600000

open scoped Classical
open ProdCost
noncomputable section
variable {V C W : Type} (A : Code V C W)
def size := 1 + A.m + Jn A
def cols := ∑ i ∈ Finset.range A.m, (run A (chosen A) i).trace.length
def post (k c H : ℕ) (b : Bank k c H) :=
  (scaleOp c (den A) (ec A)).trace.length + (outputT A b).trace.length +
  ∑ e : DTree.Bar k A.m, (writeBar A b e).trace.length
def words (k c H : ℕ) := (pre A c H+1)*cap k + (k+A.m+6)+1
/-- Additional control slots for the selection of factors, endpoint tests,
table accesses, indices, and emitting the variable-length fields. -/
def slots (k c H : ℕ) (b : Bank k c H) :=
  setupSteps A + tableCost A + cols A + post A k c H b +
    64*A.m*(Jn A+1) + 64*(k+A.m+6)^2
def charge (k c H : ℕ) (b : Bank k c H) :=
  slots A k c H b * tariff (words A k c H)

def wc (k c H : ℕ) := (c+H+1000)*cap k + (k+9)
def sc (k : ℕ) := 2400 + (2+(k+2)*(k+7))*cap k + 64*(k+7)^2
def costFactor (k c H : ℕ) := sc k * (16 * wc k c H ^ 2)
lemma bs : 1 ≤ size A ∧ A.m ≤ size A ∧ Jn A ≤ size A ∧
    size A ≤ (size A)^2 ∧ rounds A ≤ 31*size A := by
  have ht : 1 ≤ size A := by unfold size;omega
  refine ⟨ht,by unfold size;omega,by unfold size;omega,?_,by unfold rounds width size;omega⟩
  rw [pow_two]; exact Nat.le_mul_of_pos_left _ ht

lemma words_bound (k c H : ℕ) : words A k c H + 1 ≤ wc k c H * (size A)^2 := by
  let s := size A
  obtain ⟨h,hm,hj,h2,hr⟩ := bs A
  have u : 61+4*A.m+14*Jn A ≤ 79*s := by unfold s;omega
  have v : 1+8*Jn A ≤ 9*s := by unfold s;omega
  have e : rotCost A ≤ 711*s^2 := by
    exact (Nat.mul_le_mul u v).trans (le_of_eq (by ring))
  have g : c+H ≤ (c+H)*s^2 := Nat.le_mul_of_pos_right _ (by unfold s;omega)
  have he : pre A c H + 1 ≤ (c+H+1000)*s^2 := by
    rw [Nat.add_mul]
    unfold pre
    unfold s at *
    omega
  have hk : k ≤ k*s^2 := Nat.le_mul_of_pos_right _ (by unfold s;omega)
  have hf : k+A.m+6+1+1 ≤ (k+9)*s^2 := by
    rw [Nat.add_mul]
    unfold s at *
    omega
  exact (show words A k c H + 1 = (pre A c H+1)*cap k + (k+A.m+6+1+1) by
    unfold words;omega).le.trans ((Nat.add_le_add (Nat.mul_le_mul_right (cap k) he) hf).trans
      (le_of_eq (by unfold wc s;ring)))

lemma post_bound (hm : 0 < A.m) (k c H : ℕ) (b : Bank k c H) :
    post A k c H b ≤ (2+(k+2)*(k+A.m+6))*cap k := by
  obtain ⟨x,y,h⟩ := generate A b hm
  have hz : (∑ e : DTree.Bar k A.m, (writeBar A b e).trace.length) ≤
      (k+2)*(k+A.m+6)*cap k := by
    have hu := Finset.sum_le_sum (s:=Finset.univ) (fun (e : DTree.Bar k A.m) _ => (h e).1.1)
    rw [Finset.sum_const,Finset.card_univ,smul_eq_mul] at hu
    exact hu.trans (Nat.mul_le_mul_right _ (Serial.count_le k A.m))
  unfold post
  rw [Nat.add_mul 2]
  exact Nat.add_le_add ((Nat.add_le_add x.1.1 y.1.1).trans (by rw [two_mul])) hz

theorem slots_bound (hm : 0 < A.m) (k c H : ℕ) (b : Bank k c H) :
    slots A k c H b ≤ sc k * (size A)^2 := by
  let s := size A
  obtain ⟨h,hm',hj,h2,hr⟩ := bs A
  have hc : cols A = A.m*(71*Jn A+8) := by
    simp [cols,run_length]
  have hs : setupSteps A ≤ 1103*s^2 := by
    obtain ⟨_,_,_,_,_,_,ht⟩ := setup A
    have hu : rounds A*(rounds A+4) ≤ 1085*s^2 :=
      (Nat.mul_le_mul hr (show rounds A+4 ≤ 35*size A by omega)).trans
        (le_of_eq (by unfold s; ring))
    unfold s at *
    omega
  have he : tableCost A ≤ 64*s^2 :=
    (table_bound A).trans ((Nat.mul_le_mul (Nat.mul_le_mul_left 64 hm') hj).trans
      (le_of_eq (by unfold s; ring)))
  have hh : cols A ≤ 79*s^2 := by
    rw [hc]
    exact (Nat.mul_le_mul hm' (show 71*Jn A+8 ≤ 79*size A by omega)).trans
      (le_of_eq (by unfold s;ring))
  have hl : 64*A.m*(Jn A+1) ≤ 128*s^2 :=
    (Nat.mul_le_mul (Nat.mul_le_mul_left 64 hm') (show Jn A+1 ≤ 2*size A by omega)).trans
      (le_of_eq (by unfold s;ring))
  have hv : k+A.m+6 ≤ (k+7)*s := by
    rw [Nat.add_mul]
    have := Nat.le_mul_of_pos_right k h
    unfold s;omega
  have hp : post A k c H b ≤ (2+(k+2)*(k+7))*cap k*s^2 := by
    apply (post_bound A hm k c H b).trans
    have hv' := Nat.mul_le_mul_left (k+2) (hv.trans (Nat.mul_le_mul_left _ h2))
    have ht := Nat.add_le_add (show 2 ≤ 2*s^2 by unfold s;omega) hv'
    exact (Nat.mul_le_mul_right (cap k) ht).trans (le_of_eq (by unfold s;ring))
  have hx : 64*(k+A.m+6)^2 ≤ 64*(k+7)^2*s^2 := by
    rw [Nat.mul_assoc 64]
    exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left hv 2).trans (by rw [mul_pow]))
  unfold slots sc
  rw [Nat.add_mul, Nat.add_mul (2400:ℕ)]
  unfold s at *
  omega

theorem sixth (hm : 0 < A.m) (k c H : ℕ) (b : Bank k c H) :
    charge A k c H b ≤ costFactor k c H * (size A)^6 := by
  have ht := Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left (words_bound A k c H) 2)
  exact (Nat.mul_le_mul (slots_bound A hm k c H b) ht).trans
    (le_of_eq (by unfold costFactor; ring))
#print axioms words_bound
#print axioms post_bound
#print axioms slots_bound
#print axioms sixth
end

end SignedWalk.Circle.Radix.Size.Work

