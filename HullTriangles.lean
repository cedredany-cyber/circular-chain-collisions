import HullCover
namespace SignedWalk.Circle.Hull
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {L R H u s : ℝ} {S : Plane → Prop}

theorem segment (w : 0 < L+R) (l : S (-L,0)) (r : S (R,0))
    {x : ℝ} (xl : -L ≤ x) (xr : x ≤ R) : hull S (x,0) := by
  let t := (x+L)/(L+R)
  have ht : 0 ≤ t := div_nonneg (by linarith) w.le
  have t1 : t ≤ 1 := (div_le_iff₀ w).mpr (by linarith)
  have e : t*(L+R) = x+L := div_mul_cancel₀ _ w.ne'
  have eq : blend t (-L,0) (R,0) = (x,0) := by
    apply Prod.ext <;> dsimp [blend] <;> linarith
  rw [← eq]
  exact .join (.vertex l) (.vertex r) ht t1

theorem triangle_inside (w : 0 < L+R) (ht : 0 < H)
    (sg : s=1 ∨ s= -1) (l : S (-L,0)) (r : S (R,0)) (a : S (u,s*H))
    {p : Plane} (side : 0 ≤ s*p.2) (inside : tent L R u H s p) :
    hull S p := by
  obtain ⟨toTop,lo,hi⟩ := inside
  have sq : s*(s*p.2)=p.2 := by rcases sg with rfl|rfl <;> ring
  rcases toTop.eq_or_lt with atTop|below
  · have xy : p.1 = u := by
      rw [atTop] at lo hi
      apply mul_left_cancel₀ ht.ne'
      linarith only [lo,hi]
    rw [atTop] at sq
    have e : p=(u,s*H) := Prod.ext xy sq.symm
    rw [e]
    exact .vertex a
  · let t := s*p.2/H
    have t0 : 0 ≤ t := div_nonneg side ht.le
    have t1 : t < 1 := (div_lt_iff₀ ht).mpr (by linarith)
    have tH : t*H = s*p.2 := div_mul_cancel₀ _ ht.ne'
    let x := (p.1-t*u)/(1-t)
    have x0 : x*(1-t) = p.1-t*u := div_mul_cancel₀ _ (by linarith : 1-t ≠ 0)
    have xl : -L ≤ x := by
      apply (le_div_iff₀ (by linarith : 0 < 1-t)).mpr
      apply le_of_mul_le_mul_left _ ht
      rw [← tH] at lo
      linarith only [lo]
    have xr : x ≤ R := by
      apply (div_le_iff₀ (by linarith : 0 < 1-t)).mpr
      apply le_of_mul_le_mul_left _ ht
      rw [← tH] at hi
      linarith only [hi]
    have eq : blend t (x,0) (u,s*H) = p := by
      apply Prod.ext <;> dsimp [blend]
      · linarith only [x0]
      · rw [← tH] at sq
        linarith only [sq]
    rw [← eq]
    exact .join (segment w l r xl xr) (.vertex a) t0 t1.le

def Triangle (L R u H s : ℝ) (p : Plane) := 0 ≤ s*p.2 ∧ tent L R u H s p

theorem triangles_cover {v K : ℝ} (w : 0 < L+R) (ht : 0 < H) (hk : 0 < K)
    (sg : s=1 ∨ s= -1) (l : S (-L,0)) (r : S (R,0))
    (top : S (u,s*H)) (bot : S (v,-s*K))
    (t : ∀ p, S p → tent L R u H s p) (b : ∀ p, S p → tent L R v K (-s) p)
    (p : Plane) :
    hull S p ↔ Triangle L R u H s p ∨ Triangle L R v K (-s) p := by
  have ng : -s=1 ∨ -s= -1 := by rcases sg with rfl|rfl <;> simp
  constructor
  · intro h
    rcases le_total 0 (s*p.2) with side|side
    · exact .inl ⟨side,hull_tent t h⟩
    · exact .inr ⟨by linarith,hull_tent b h⟩
  · rintro (⟨a,c⟩|⟨a,c⟩)
    · exact triangle_inside w ht sg l r top a c
    · exact triangle_inside w hk ng l r bot a c

#print axioms segment
#print axioms triangle_inside
#print axioms triangles_cover
end
end SignedWalk.Circle.Hull
