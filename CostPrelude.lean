import CostSearch
import BitRotCode
namespace SignedWalk.Circle.Radix.Size.Work
set_option autoImplicit false
set_option maxHeartbeats 2600000

variable {V C W : Type} (A : Code V C W)
noncomputable def rounds := width A.m (Jn A)
noncomputable def chosen := pick (Dstar A) (rounds A)

theorem admissible (hm : 0 < A.m) :
    chosen A ≤ Dstar A ∧ A.Admissible ((chosen A:ℝ)/(Dstar A:ℝ)) := by
  have he : chosen A = ⌊(Dstar A:ℝ)*(Real.sqrt 2-1)⌋₊+1 := by
    unfold chosen rounds width
    rw [show 31+2*A.m+7*Jn A = (30+2*A.m+7*Jn A)+1 by omega]
    exact (correct _ _ (star_bound A)).1
  rw [he]
  let a := Real.sqrt 2 - 1
  have hc : 0 ≤ a := by
    unfold a
    nlinarith [Real.sqrt_nonneg 2,Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  have lt : a < 1 := by
    unfold a
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  let d : ℝ := Dstar A
  have dp : 0 < d := Nat.cast_pos.mpr (by unfold Dstar; exact Nat.mul_pos (Nat.mul_pos (by decide) hm) (den_pos A))
  let p := ⌊d*a⌋₊+1
  have lo : d*a < (p:ℝ) := by simpa [p] using Nat.lt_floor_add_one (d*a)
  have hi : (p:ℝ) ≤ d*a+1 := by
    simpa [p] using add_le_add_left (Nat.floor_le (mul_nonneg dp.le hc)) (1:ℝ)
  have le : p ≤ Dstar A := by
    exact Nat.succ_le_of_lt (Nat.floor_lt (mul_nonneg dp.le hc) |>.mpr
      (show d*a < d from by nlinarith))
  refine ⟨le,?_⟩
  change A.Admissible ((p:ℝ)/d)
  refine ⟨(lt_div_iff₀ dp).mpr (by rw [mul_comm];exact lo),
    (div_le_iff₀ dp).mpr (by rw [one_mul]; exact Nat.cast_le.mpr le),?_⟩
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < den A from Nat.cast_pos.mpr (den_pos A))
  rw [margin]
  change 1000*(A.m:ℝ)*((p:ℝ)/d-a)*(den A:ℝ) ≤ 1
  have eq : d = 1000*(A.m:ℝ)*(den A:ℝ) := by simp [d,Dstar]
  calc
    _ = d*((p:ℝ)/d-a) := by rw [eq];ring
    _ = (p:ℝ)-d*a := by rw [mul_sub,mul_div_cancel₀ _ dp.ne']
    _ ≤ 1 := by linarith

/-- Printing all successive powers needs exactly n multiplications. -/
def stair (a b : ℕ) : ℕ → ℕ × List ℕ
  | 0 => (a,[])
  | j+1 =>
    let r := stair a b j
    let x := r.1*b
    (x,x::r.2)
theorem stair_spec (a b j : ℕ) (hb : 0 < b) :
    (stair a b j).1 = a*b^j ∧ (stair a b j).2.length = j ∧
    ∀ x ∈ (stair a b j).2, x ≤ a*b^j := by
  induction j with
  | zero => simp [stair]
  | succ j ih =>
    simp only [stair,ih.1,pow_succ,mul_assoc,List.length_cons,ih.2.1,List.mem_cons]
    refine ⟨trivial,trivial,?_⟩
    rintro x (rfl|hx)
    · exact le_rfl
    · rw [←mul_assoc]
      exact (ih.2.2 x hx).trans (Nat.le_mul_of_pos_right _ hb)

/-- Cost the entire mask afresh in every trial, even if it is shared.
The outer bound pays for the constant-size setup and final subtraction. -/
noncomputable def setupSteps :=
  (stair (1000000*(A.m+1)) 128 (Jn A)).2.length +
  (stair 128 128 A.aux.length).2.length +
  (pivots (Dstar A) (rounds A)).2.length * (rounds A + 4) + 16

theorem setup :
    let b := rounds A
    let D := stair (1000000*(A.m+1)) 128 (Jn A)
    let g := stair 128 128 A.aux.length
    D.1 = den A ∧ g.1 = 128*128^A.aux.length ∧
    (∀ x ∈ D.2, x ≤ 2^b) ∧ (∀ x ∈ g.2, x ≤ 2^b) ∧
    (∀ z ∈ (pivots (Dstar A) b).2, z*z < 2^(2*b)) ∧
    2*Dstar A*Dstar A < 2^(2*b) ∧
    setupSteps A ≤ 2*Jn A + b*(b+4)+16 := by
  have ds := stair_spec (1000000*(A.m+1)) 128 (Jn A) (by decide)
  have gs := stair_spec 128 128 A.aux.length (by decide)
  have rs := correct _ _ (star_bound A)
  have er : rounds A = (30+2*A.m+7*Jn A)+1 := by unfold rounds width;omega
  have hl : A.aux.length ≤ Jn A := by simp [Jn]
  have lt : 128*128^A.aux.length ≤ 2^rounds A := by
    rw [←pow_succ',show 128=(2:ℕ)^7 by decide,←pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  refine ⟨ds.1,gs.1,fun x hx => (ds.2.2 x hx).trans ((den_bound A).trans
    (Nat.pow_le_pow_right (by decide) (by omega))),fun x hx => (gs.2.2 x hx).trans lt,?_,?_,?_⟩
  · rw [er];exact rs.2.2.2
  · rw [er];exact rs.2.2.1
  · simp only [setupSteps,ds.2.1,gs.2.1,er,rs.2.1]
    omega

#print axioms admissible
#print axioms stair_spec
#print axioms setup

end SignedWalk.Circle.Radix.Size.Work

