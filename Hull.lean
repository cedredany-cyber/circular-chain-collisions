import HullCover
namespace SignedWalk.Circle.Hull
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
variable {L R H u s A B C X Y z γ : ℝ} {V : Plane → Prop}

theorem downward (sg : s=1 ∨ s= -1) (neg : s*Y < 0) : (-s)*Y=|Y| := by
  rcases sg with rfl|rfl
  · rw [abs_of_neg (by linarith : Y < 0)];ring
  · rw [abs_of_pos (by linarith : 0 < Y)];ring

theorem favourable_area
    (ha : |A| = a) (hb : |B| = b) (hc : |C| = c)
    (xd : |X| ≤ 1) (high : 225 ≤ |Y|) (yd : |Y| ≤ b)
    (vs : ∀ p, V p → strip p) (good : favourable A B C Y) :
    area (vertices A B C X Y V) = (a+b)*(c+|Y|)/2 := by
  obtain ⟨L,R,bs⟩ := bases ha hb
  obtain ⟨w,lp,rp⟩ := bs.exactBase good.1
  obtain ⟨s,sg,cs⟩ := directions hc
  have n : 0 ≤ L+R := by linarith [bs.l,bs.r]
  have yl := downward sg ((height_sign sg cs).mp good.2)
  have lh : vertices A B C X Y V (-L,0) := by
    rcases lp with h|h <;> simp [vertices,h]
  have rh : vertices A B C X Y V (R,0) := by
    rcases rp with h|h <;> simp [vertices,h]
  have top := half_eq n (by norm_num [c] : 0 < c) (cover_top bs sg cs xd yd vs)
    lh rh (a:=(0,C)) (by simp [vertices]) cs
  have bot := half_eq n (by linarith : 0 < |Y|)
    (cover_bottom bs sg cs xd vs high xd (fun _ => ⟨rfl,rfl⟩))
    lh rh (a:=(X,Y)) (by simp [vertices]) yl
  rw [area_sides _ _ sg,top,bot,w]
  ring

theorem unfavourable_area
    (ha : |A| = a) (hb : |B| = b) (hc : |C| = c)
    (xd : |X| ≤ 1) (high : 225 ≤ |Y|) (yd : |Y| ≤ b)
    (vs : ∀ p, V p → strip p) (bad : ¬ favourable A B C Y) :
    2*area (vertices A B C X Y V) ≤ max ((a+225)*(c+b)) ((a+b)*(c+225)) := by
  obtain ⟨L,R,bs⟩ := bases ha hb
  obtain ⟨s,sg,cs⟩ := directions hc
  have n : 0 ≤ L+R := by linarith [bs.l,bs.r]
  have top := half_le n (by norm_num [c] : 0 < c) (cover_top bs sg cs xd yd vs)
  rw [area_sides _ _ sg]
  by_cases neg : s*Y < 0
  · have bot := half_le n (by linarith : 0 < |Y|)
      (cover_bottom bs sg cs xd vs high xd (fun _ => ⟨rfl,rfl⟩))
    have nw := bs.narrow (fun h => bad ⟨h,(height_sign sg cs).mpr neg⟩)
    apply le_trans _ (le_max_left _ _)
    have z := mul_le_mul_of_nonneg_left yd n
    rw [nw] at top bot z
    linarith only [top,bot,z]
  · have bot := half_le n (by norm_num : (0:ℝ) < 225)
      (cover_bottom bs sg cs xd vs (le_refl 225) (by norm_num : |(0:ℝ)| ≤ 1)
        (fun h => False.elim (neg h)))
    apply le_trans _ (le_max_right _ _)
    linarith only [top,bot,mul_le_mul_of_nonneg_right bs.width
      (show 0 ≤ c+225 by norm_num [c])]

theorem strict_gap (small : b*γ^2 < 8) :
    max ((a+225)*(c+b)) ((a+b)*(c+225)) < (a+b)*(c+b-1) ∧
    (a+b)*(c+b-1) < 2*T2 γ := by
  constructor
  · apply max_lt <;> norm_num [a,b,c]
  · unfold T2
    have := mul_lt_mul_of_pos_left small (by norm_num [a,b] : 0 < a+b)
    linarith only [this]

theorem selection
    (ha : |A| = a) (hb : |B| = b) (hc : |C| = c)
    (xd : |X| ≤ 1) (height : |Y| = b*z) (high : b-1 < b*z) (up : z ≤ 1)
    (vs : ∀ p, V p → strip p) (small : b*γ^2 < 8) :
    T2 γ < area (vertices A B C X Y V) ↔
      favourable A B C Y ∧ 1-γ^2/8 < z := by
  have lo : 225 ≤ |Y| := by rw [height]; exact le_trans (by norm_num [b]) high.le
  have hi : |Y| ≤ b := by rw [height];exact mul_le_of_le_one_right (by norm_num [b]) up
  by_cases good : favourable A B C Y
  · rw [favourable_area ha hb hc xd lo hi vs good,height,and_iff_right good]
    unfold T2
    have p : 0 < a+b := by norm_num [a,b]
    have q : 0 < b := by norm_num [b]
    rw [div_lt_div_iff_of_pos_right (by norm_num : (0:ℝ)<2),mul_lt_mul_iff_right₀ p,
      add_lt_add_iff_left,mul_lt_mul_iff_right₀ q]
  · have u := unfavourable_area ha hb hc xd lo hi vs good
    have g := strict_gap small
    exact iff_of_false (by linarith only [u,g.1,g.2]) (fun h => good h.1)

theorem distinguish (x y : ℝ) :
    (a+b)*(c+b*x)/2 = (a+b)*(c+b*y)/2 ↔ x=y := by
  unfold a b c
  constructor <;> intro h <;> linarith

#print axioms favourable_area
#print axioms unfavourable_area
#print axioms strict_gap
#print axioms selection
#print axioms distinguish
end
end SignedWalk.Circle.Hull
