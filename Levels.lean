import Fibre
namespace SignedWalk.Circle.Radix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

open Finset
variable {α : Type}
def profile (s : ℝ) (o : State) (l : List α) (f : α → ℤ) := step s (l.map f) o
lemma times (s : ℝ) (o p : State) (l : List α) (f g : α → ℤ) :
    profile s o l f * profile s p l g = profile s (o*p) l (fun i => f i + g i) := by
  induction l generalizing s with
  | nil => rfl
  | cons a l ih =>
    simp only [profile,List.map_cons,step,zpow_add] at *
    rw [mul_mul_mul_comm,ih]
lemma flip (s : ℝ) (o : State) (l : List α) (f : α → ℤ) :
    (profile s o l f)⁻¹ = profile s o⁻¹ l (fun i => -f i) := by
  induction l generalizing s with
  | nil => rfl
  | cons a l ih =>
    simp only [profile,List.map_cons,step,zpow_neg,mul_inv] at *
    rw [ih]
lemma alt (a b : State) (h : a.val.1=b.val.1) : a=b ∨ a=b⁻¹ := by
  have t := a.property
  rw [h] at t
  have g : a.val.2^2=b.val.2^2 := by linarith [b.property]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp g with e|e
  · exact .inl (Subtype.ext (Prod.ext h e))
  · exact .inr (Subtype.ext (Prod.ext h e))

theorem distinct (s : ℝ) (o : State) (l : List α) (f g : α → ℤ)
    (hs : 0 < s) (h1 : s ≤ 1/100)
    (ho : 0 < δ o) (tiny : δ o ≤ after s l/100)
    (hf : ∀ i ∈ l, -2 ≤ f i ∧ f i ≤ 2) (hg : ∀ i ∈ l, -2 ≤ g i ∧ g i ≤ 2) :
    (profile s o l f).val.1 = (profile s o l g).val.1 ↔ ∀ i ∈ l, f i = g i := by
  have t := next_bound l s hs
  have v (p : State) (k : α → ℤ) (hp : δ p ≤ 2*δ o)
      (hk : ∀ i ∈ l, -4 ≤ k i ∧ k i ≤ 4) (e : profile s p l k = 1) :
      (∀ i ∈ l, k i = 0) ∧ p=1 := by
    have hh : ∀ n ∈ l.map k, (n.natAbs:ℝ) ≤ 8 := by
      intro n hn
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hn
      have b : (k i).natAbs ≤ 8 := by have := hk _ hi;omega
      exact_mod_cast b
    have ee := (vanish _ s p hs h1 hh (by rw [after_map];linarith [t.1])).mp e
    simpa using ee
  constructor
  · intro h
    rcases alt _ _ h with e|e
    · have he := mul_inv_cancel (profile s o l g)
      have ee : profile s o l f * (profile s o l g)⁻¹ = 1 := by rw [e];exact he
      rw [flip,times] at ee
      have z := v (o*o⁻¹) (fun i => f i + -g i) (by rw [mul_inv_cancel,δone];linarith)
        (fun i hi => by have := hf _ hi;have := hg _ hi;omega) ee
      intro i hi
      have h := z.1 i hi
      simp only [add_neg_eq_zero] at h
      exact h
    · have ee : profile s o l f * profile s o l g = 1 := by rw [e,inv_mul_cancel]
      rw [times] at ee
      have z := v (o*o) (fun i => f i + g i) (by linarith [sub o o])
        (fun i hi => by have := hf _ hi;have := hg _ hi;omega) ee
      have h2 : o ^ (2:ℤ) = 1 := by rw [show (2:ℤ)=1+1 by decide,zpow_add,zpow_one];exact z.2
      have y := (nonzero_power o 2 ho (by norm_num;linarith [t.2])).mp h2
      contradiction
  · intro he
    unfold profile
    rw [List.map_congr_left he]

#print axioms distinct

end
end SignedWalk.Circle.Radix
