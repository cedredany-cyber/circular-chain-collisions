/-
Auxiliary labels and favourable sign choices in the fixed gauge.
-/
import Bars

namespace SignedWalk.Circle.Bars
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

theorem radial_ne {p q : Plane} {r s : ℝ} (hp : d O p = r) (hq : d O q = s) (h : r≠s) :
    p ≠ q := by
  rintro rfl
  exact h (hp.symm.trans hq)

theorem no_auxiliary_collisions {Q : ℝ} (hQ : 0 < Q) {t : ℕ → State} {m : ℕ}
    {p : ℕ → Plane} {A B C D : Plane} (hf : Framework Q t m p A B C D) (hne : D.2 ≠ 0)
    (i : ℕ) (hi : i ≤ m) : [p i,O,A,B,C,D].Nodup := by
  obtain ⟨s,u,v,w,z,_,_,hv,_⟩ := (framework_iff hQ t m p A B C D).mp hf
  have hb : B.2 = 0 := by rw [hv];simp [embed,scale,horizontal_val]
  have bd : B ≠ D := fun he => hne (he ▸ hb)
  obtain ⟨hp,ha,hb,hc,hd⟩ := hf
  have hr := hp.2.1 i hi
  have ho : d O O = 0 := ambient.self _
  have lt1 : 0 < Q*R₀ := mul_pos hQ Rpos
  have lt2 : Q*R₀ < Q*b := mul_lt_mul_of_pos_left (by norm_num [R₀,a,b,H,c]) hQ
  have lt3 : Q*b < Q*a := mul_lt_mul_of_pos_left (by norm_num [a,b,H,c]) hQ
  have lt4 : Q*a < Q*c := mul_lt_mul_of_pos_left (by norm_num [a,c]) hQ
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,
    and_true]
  refine ⟨⟨radial_ne hr ho ?_,radial_ne hr ha.1 ?_,radial_ne hr hb.1 ?_,radial_ne hr hc.1 ?_,
    radial_ne hr hd.1 ?_⟩,⟨radial_ne ho ha.1 ?_,radial_ne ho hb.1 ?_,radial_ne ho hc.1 ?_,
    radial_ne ho hd.1 ?_⟩,⟨radial_ne ha.1 hb.1 ?_,radial_ne ha.1 hc.1 ?_,radial_ne ha.1 hd.1 ?_⟩,
    ⟨radial_ne hb.1 hc.1 ?_,bd⟩,⟨radial_ne hc.1 hd.1 ?_,by simp⟩⟩ <;> linarith

theorem opposite_horizontal {R S : ℝ} (hR : 0 < R) (hS : 0 < S) (u v : Bool) :
    (embed R (horizontal u)).1 * (embed S (horizontal v)).1 < 0 ↔ v = (!u) := by
  cases u <;> cases v <;>
    simp [embed,scale,horizontal_val,not_lt.mpr (mul_pos hR hS).le,mul_pos hR hS]

def wanted (x : State) (w : Bool) := if x.val.1<0 then w else !w

theorem opposite_vertical {R S : ℝ} (hR : 0 < R) (hS : 0 < S) (x : State)
    (hx : x.val.1 ≠ 0) (w z : Bool) :
    (embed R (vertical w)).2 * (embed S (quarter x z)).2 < 0 ↔ z = wanted x w := by
  rcases lt_or_gt_of_ne hx with h|h
  · have hs := mul_neg_of_pos_of_neg hR (mul_neg_of_pos_of_neg hS h)
    cases w <;> cases z <;>
      simp [embed,scale,vertical_val,quarter,act,sense,bar,J,wanted,h,hs,hs.le]
  · have hs := mul_pos hR (mul_pos hS h)
    cases w <;> cases z <;>
      simp [embed,scale,vertical_val,quarter,act,sense,bar,J,wanted,not_lt.mpr h.le,hs,hs.le]

/-- For any fixed word with nonzero horizontal end coordinate, the two
signs u and w are completely free. They determine the other two uniquely. -/
theorem favourable_iff {Q : ℝ} (hQ : 0 < Q) {t : ℕ → State} {m : ℕ} {p : ℕ → Plane}
    {A B C D : Plane} {s : Word} {u v w z : Bool}
    (h : coded Q t m p A B C D s u v w z)
    (hx : (act J (walk (spins J t) s m)).val.1 ≠ 0) :
    A.1*B.1 < 0 ∧ C.2*D.2 < 0 ↔
      v = (!u) ∧ z = wanted (act J (walk (spins J t) s m)) w := by
  obtain ⟨_,rfl,rfl,rfl,rfl⟩ := h
  rw [opposite_horizontal (mul_pos hQ apos) (mul_pos hQ bpos),
    opposite_vertical (mul_pos hQ cpos) (mul_pos hQ bpos) _ hx]

#print axioms no_auxiliary_collisions
#print axioms favourable_iff
end
end SignedWalk.Circle.Bars
