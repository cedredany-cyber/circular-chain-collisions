import HullJoin
import HullPoles
namespace SignedWalk.Circle.Hull
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

def poleSet (k : ℕ) (P : ℕ → Vec) (v : Vec) := ∃ i ≤ k, v=P i

theorem affine_map {P Q : Vec → Prop} (f : Vec → Vec)
    (points : ∀ p, P p → Q (f p))
    (linear : ∀ p q t, f (vmix t p q) = vmix t (f p) (f q))
    {x : Vec} (h : vHull P x) : vHull Q (f x) := by
  induction h with
  | vertex hp => exact .vertex (points _ hp)
  | join _ _ a b j k => rw [linear];exact .join j k a b

theorem center_unit (w : State) (hc : w.val.1 < 0) (k : ℕ) :
    vHull (poleSet k (Bars.simplex w k)) noVec := by
  match k with
  | 0 =>
    apply vHull.vertex
    exact ⟨0,le_rfl,by rw [Bars.simplex];rfl⟩
  | 1 =>
    have e : vmix (1/2) (Bars.simplex w 1 0) (Bars.simplex w 1 1) = noVec := by
      funext i; norm_num [vmix,Bars.simplex,noVec]
    rw [← e]
    exact .join (.vertex ⟨0,by omega,rfl⟩) (.vertex ⟨1,le_rfl,rfl⟩) (by norm_num) (by norm_num)
  | k+2 =>
    have base : vHull (poleSet (k+2) (Bars.simplex w (k+2))) (Bars.base w (k+1) noVec) := by
      apply affine_map (Bars.base w (k+1)) _ _ (center_unit w hc (k+1))
      · rintro p ⟨i,hi,rfl⟩
        refine ⟨i,by omega,?_⟩
        rw [Bars.simplex]
        simp [show i ≠ k+2 by omega]
      · intro p q t
        funext i
        by_cases h : i=k+1 <;> simp [Bars.base,vmix,h] <;> ring
    let t := -w.val.1 / (1-w.val.1)
    have h : 0 < 1-w.val.1 := by linarith
    have e : vmix t (Bars.base w (k+1) noVec) (Bars.apex (k+1)) = noVec := by
      have hh : t*(1-w.val.1) = -w.val.1 := div_mul_cancel₀ _ h.ne'
      funext i
      by_cases g : i=k+1 <;> simp [Bars.base,vmix,Bars.apex,noVec,g]
      linarith only [hh]
    have top : poleSet (k+2) (Bars.simplex w (k+2)) (Bars.apex (k+1)) := by
      refine ⟨k+2,le_rfl,?_⟩
      rw [Bars.simplex]; simp
    rw [← e]
    exact .join base (.vertex top) (div_nonneg (by linarith) h.le)
      ((div_le_iff₀ h).mpr (by linarith))
termination_by k

def truncate (k : ℕ) (x : Vec) : Vec := fun i => if i<k then x i else 0
def actual (w : State) (k : ℕ) (i : ℕ) : Vec := truncate k (scaledPoles w k 252 i)

theorem center (w : State) (hc : w.val.1 < 0) (k : ℕ) :
    vHull (poleSet k (actual w k)) noVec := by
  let f : Vec → Vec := fun x => truncate k (fun i => 252*x i)
  have e : f noVec = noVec := by funext i; simp [f,noVec,truncate]
  rw [← e]
  apply affine_map f _ _ (center_unit w hc k)
  · rintro p ⟨i,hi,rfl⟩
    exact ⟨i,hi,rfl⟩
  · intro p q t
    funext j
    by_cases h : j<k <;> simp [f,truncate,vmix,h]; ring

theorem actual_det (w : State) (k : ℕ) :
    lap k (poles k (actual w k)) = 252^k * lap k (poles k (Bars.simplex w k)) := by
  cases k with
  | zero => norm_num [lap]
  | succ k =>
    rw [← scaled_det]
    congr 1
    funext i j
    unfold poles actual truncate
    simp [show k-i<k+1 by omega]

theorem actual_ne (w : State) (hc : w.val.1 < 0) (hs : 0 < w.val.2)
    (k : ℕ) : lap k (poles k (actual w k)) ≠ 0 := by
  rw [actual_det]
  cases k with
  | zero => norm_num [lap]
  | succ k => exact (mul_pos (pow_pos (by norm_num) _) (poles_pos w hc hs k)).ne'

#print axioms center
#print axioms actual_det
#print axioms actual_ne
end
end SignedWalk.Circle.Hull
