import HullLift
import HullTriangles
namespace SignedWalk.Circle.Hull
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
variable {L R H K u v s : ℝ} {S : Plane → Prop}

theorem split_sector (p : Plane) (l : 0 ≤ L) (r : 0 ≤ R) :
    Triangle L R u H s p ↔ Triangle L 0 u H s p ∨ Triangle 0 R u H s p := by
  constructor
  · rintro ⟨a,y,x,z⟩
    by_cases h : H*p.1 ≤ u*(s*p.2)
    · exact .inl ⟨a,y,x,by linarith only [h]⟩
    · exact .inr ⟨a,y,by linarith only [h],z⟩
  · rintro (⟨a,y,x,z⟩|⟨a,y,x,z⟩)
    · exact ⟨a,y,x,by linarith only [z,mul_le_mul_of_nonneg_left y r]⟩
    · exact ⟨a,y,by linarith only [x,mul_le_mul_of_nonneg_left y l],z⟩

theorem sector_boundary {p : Plane} (a : Triangle L 0 u H s p)
    (b : Triangle 0 R u H s p) : H*p.1 = u*(s*p.2) := by
  linarith only [a.2.2.2,b.2.2.1]

theorem half_boundary {p : Plane} (sg : s=1 ∨ s= -1) (a : Triangle L R u H s p)
    (b : Triangle L R v K (-s) p) : p.2 = 0 := by
  have x := a.1
  have y := b.1
  rcases sg with rfl|rfl <;> linarith

def coneFan (L R u H v K s : ℝ) : Fan :=
  [((-L,0),(u,s*H)), ((R,0),(u,s*H)), ((-L,0),(v,-s*K)), ((R,0),(v,-s*K))]

theorem coneFan_area (sg : s=1 ∨ s= -1) (l : 0 < L) (r : 0 < R)
    (ht : 0 < H) (hk : 0 < K) (u v : ℝ) :
    fanArea (coneFan L R u H v K s) = (L+R)*(H+K)/2 := by
  have se : |s|=1 := by rcases sg with rfl|rfl <;> norm_num
  simp only [coneFan,fanArea,det,zero_mul,sub_zero,add_zero,abs_mul,abs_neg,
    abs_of_pos l,abs_of_pos r,abs_of_pos ht,abs_of_pos hk,se]
  ring

def diamond (L R u H v K s : ℝ) (p : Plane) :=
  Triangle L R u H s p ∨ Triangle L R v K (-s) p

theorem diamond_split (l : 0 ≤ L) (r : 0 ≤ R) (p : Plane) :
    diamond L R u H v K s p ↔
      (Triangle L 0 u H s p ∨ Triangle 0 R u H s p) ∨
      (Triangle L 0 v K (-s) p ∨ Triangle 0 R v K (-s) p) := by
  rw [diamond,split_sector p l r,split_sector p l r]

theorem cover_diamond
    (t : ∀ p, S p → tent L R u H s p)
    (b : ∀ p, S p → tent L R v K (-s) p) :
    ∀ p, hull S p → diamond L R u H v K s p := by
  intro p h
  rcases le_total 0 (s*p.2) with side|side
  · exact .inl ⟨side,hull_tent t h⟩
  · exact .inr ⟨by linarith,hull_tent b h⟩

variable {A B C X Y : ℝ} {V : Plane → Prop}

theorem scaled_favourable (k : ℕ) (P : ℕ → Vec)
    (ha : |A| = a) (hb : |B| = b) (hc : |C| = c)
    (xd : |X| ≤ 1) (high : 225 ≤ |Y|) (yd : |Y| ≤ b)
    (vs : ∀ p, V p → strip p) (good : favourable A B C Y) :
    ∃ L R s, 225 ≤ L ∧ 225 ≤ R ∧ (s=1 ∨ s= -1) ∧
      (∀ p, hull (vertices A B C X Y V) p ↔ diamond L R 0 c X |Y| s p) ∧
      fanVol k P (coneFan L R 0 c X |Y| s) =
        factor k P * area (vertices A B C X Y V) := by
  obtain ⟨L,R,bs⟩ := bases ha hb
  obtain ⟨w,lp,rp⟩ := bs.exactBase good.1
  obtain ⟨s,sg,cs⟩ := directions hc
  have yl := downward sg ((height_sign sg cs).mp good.2)
  have lh : vertices A B C X Y V (-L,0) := by
    rcases lp with h|h <;> simp [vertices,h]
  have rh : vertices A B C X Y V (R,0) := by
    rcases rp with h|h <;> simp [vertices,h]
  have ct : s*c=C := by rcases sg with rfl|rfl <;> linarith
  have yt : -s*|Y|=Y := by rcases sg with rfl|rfl <;> linarith
  refine ⟨L,R,s,bs.l,bs.r,sg,?_,?_⟩
  · exact triangles_cover (by linarith [bs.l,bs.r]) (by norm_num [c]) (by linarith) sg lh rh
      (by simp [vertices,ct]) (by simp [vertices,yt]) (cover_top bs sg cs xd yd vs)
      (cover_bottom bs sg cs xd vs high xd (fun _ => ⟨rfl,rfl⟩))
  · rw [fan_factor,coneFan_area sg (by linarith [bs.l]) (by linarith [bs.r])
      (by norm_num [c]) (by linarith),w,favourable_area ha hb hc xd high yd vs good]

theorem scaled_unfavourable (k : ℕ) (P : ℕ → Vec)
    (nd : lap k (poles k P) ≠ 0) {γ : ℝ} (small : b*γ^2 < 8)
    (ha : |A| = a) (hb : |B| = b) (hc : |C| = c)
    (xd : |X| ≤ 1) (high : 225 ≤ |Y|) (yd : |Y| ≤ b)
    (vs : ∀ p, V p → strip p) (bad : ¬ favourable A B C Y) :
    ∃ L R s v K, 225 ≤ L ∧ 225 ≤ R ∧ 225 ≤ K ∧ |v| ≤ 1 ∧ (s=1 ∨ s= -1) ∧
      (∀ p, hull (vertices A B C X Y V) p → diamond L R 0 c v K s p) ∧
      fanVol k P (coneFan L R 0 c v K s) < factor k P * T2 γ := by
  obtain ⟨L,R,bs⟩ := bases ha hb
  obtain ⟨s,sg,cs⟩ := directions hc
  have top := cover_top bs sg cs xd yd vs
  have g := strict_gap small
  have less := g.1.trans g.2
  by_cases neg : s*Y < 0
  · have bot := cover_bottom bs sg cs xd vs high xd (fun _ => ⟨rfl,rfl⟩)
    have nw := bs.narrow (fun h => bad ⟨h,(height_sign sg cs).mpr neg⟩)
    refine ⟨L,R,s,X,|Y|,bs.l,bs.r,high,xd,sg,cover_diamond top bot,?_⟩
    rw [fan_factor,coneFan_area sg (by linarith [bs.l]) (by linarith [bs.r])
      (by norm_num [c]) (by linarith),mul_lt_mul_iff_right₀ (factor_pos k P nd),nw]
    have gap := (le_max_left _ _).trans_lt less
    linarith only [gap,mul_le_mul_of_nonneg_left yd (by norm_num [a] : 0 ≤ a+225)]
  · have bot := cover_bottom bs sg cs xd vs (le_refl 225) (by norm_num : |(0:ℝ)| ≤ 1)
        (fun h => False.elim (neg h))
    refine ⟨L,R,s,0,225,bs.l,bs.r,le_rfl,by norm_num,sg,cover_diamond top bot,?_⟩
    rw [fan_factor,coneFan_area sg (by linarith [bs.l]) (by linarith [bs.r])
      (by norm_num [c]) (by norm_num),mul_lt_mul_iff_right₀ (factor_pos k P nd)]
    have gap := (le_max_right _ _).trans_lt less
    linarith only [gap,mul_le_mul_of_nonneg_right bs.width (by norm_num [c] : 0 ≤ c+225)]

#print axioms split_sector
#print axioms sector_boundary
#print axioms half_boundary
#print axioms coneFan_area
#print axioms diamond_split
#print axioms scaled_favourable
#print axioms scaled_unfavourable
end
end SignedWalk.Circle.Hull
