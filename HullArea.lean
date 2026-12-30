import Circle

/-!
For a convex hull, take the supremal polygonal area of inscribed
horizontal trapezoids in disjoint successive strips on each side of y=0.
One upper or lower edge may degenerate to a point. Every vertex must
belong to the convex hull, so by convexity the entire trapezoid does.
We store twice the area until the final normalization.
-/
namespace SignedWalk.Circle.Hull
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

def blend (t : ℝ) (p q : Plane) : Plane :=
  ((1-t)*p.1 + t*q.1, (1-t)*p.2 + t*q.2)

inductive hull (S : Plane → Prop) : Plane → Prop
| vertex {p} : S p → hull S p
| join {p q t} : hull S p → hull S q → 0 ≤ t → t ≤ 1 → hull S (blend t p q)

def slice (S : Plane → Prop) (s y l r : ℝ) :=
  ∃ p q, hull S p ∧ hull S q ∧ s*p.2 = y ∧ s*q.2 = y ∧ p.1 = l ∧ q.1 = r ∧ l ≤ r

inductive Pack (S : Plane → Prop) (s : ℝ) : ℝ → ℝ → Prop
| empty : Pack S s 0 0
| add {z A y l r y' l' r'} :
    Pack S s z A → z ≤ y → y ≤ y' →
    slice S s y l r → slice S s y' l' r' →
    Pack S s y' (A + ((r-l)+(r'-l'))*(y'-y))

def values (S : Plane → Prop) (s : ℝ) : Set ℝ := {A | ∃ z, Pack S s z A}
def half2 (S : Plane → Prop) (s : ℝ) := sSup (values S s)
def area (S : Plane → Prop) := (half2 S 1 + half2 S (-1)) / 2

def det (p q r : Plane) : ℝ :=
  (q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)

/-- The trapezoid term is the sum of the two triangle determinants.
The y coordinate is measured into the chosen half-plane. -/
theorem split_det (l r l' r' y y' : ℝ) :
    det (l,y) (r,y) (r',y') + det (l,y) (r',y') (l',y') =
        ((r-l)+(r'-l'))*(y'-y) := by
  dsimp [det]
  ring

/-- Two extended side inequalities and the summit height. On the half
s*y ≥ 0 this is the triangle with base [−L,R] and apex at (u,s*H)
when s = ±1. The extension to negative heights is convex. -/
def tent (L R u H s : ℝ) (p : Plane) :=
  s*p.2 ≤ H ∧
  (L+u)*(s*p.2) ≤ H*(p.1+L) ∧ (R-u)*(s*p.2) ≤ H*(R-p.1)

theorem hull_tent {L R u H s : ℝ} {S : Plane → Prop}
    (h : ∀ p, S p → tent L R u H s p) {p : Plane} (hp : hull S p) :
    tent L R u H s p := by
  induction hp with
  | vertex hs => exact h _ hs
  | @join p q t _ _ a b ih jk =>
    obtain ⟨i,j,k⟩ := ih
    obtain ⟨i',j',k'⟩ := jk
    have d : 0 ≤ 1-t := by linarith
    dsimp [tent,blend]
    refine ⟨?_,?_,?_⟩
    · linarith only [mul_le_mul_of_nonneg_left i d,mul_le_mul_of_nonneg_left i' a]
    · linarith only [mul_le_mul_of_nonneg_left j d,mul_le_mul_of_nonneg_left j' a]
    · linarith only [mul_le_mul_of_nonneg_left k d,mul_le_mul_of_nonneg_left k' a]

variable {L R u H s : ℝ} {S : Plane → Prop}

theorem slice_bound (h : ∀ p, S p → tent L R u H s p)
    {y l r : ℝ} (a : slice S s y l r) :
    y ≤ H ∧ H*(r-l) ≤ (L+R)*(H-y) := by
  obtain ⟨p,q,hp,hq,py,qy,pl,qr,_⟩ := a
  obtain ⟨i,j,_⟩ := hull_tent h hp
  obtain ⟨_,_,k⟩ := hull_tent h hq
  rw [py] at i j
  rw [qy] at k
  rw [pl] at j
  rw [qr] at k
  exact ⟨i,by linarith⟩

theorem pack_bound (w : 0 ≤ L+R) (e : 0 < H)
    (h : ∀ p, S p → tent L R u H s p) {z A : ℝ} (p : Pack S s z A) :
    z ≤ H ∧ H*A ≤ (L+R)*z*(2*H-z) := by
  induction p with
  | empty => exact ⟨le_of_lt e,by simp⟩
  | @add z A y l r y' l' r' _ zy yy bottom top ih =>
    obtain ⟨yt,bs⟩ := slice_bound h bottom
    obtain ⟨yt',ts⟩ := slice_bound h top
    have gap := mul_nonneg (mul_nonneg w (sub_nonneg.mpr zy))
      (show 0 ≤ 2*H-z-y by linarith only [zy,yt])
    have seg := mul_le_mul_of_nonneg_right (add_le_add bs ts) (sub_nonneg.mpr yy)
    exact ⟨yt',by linarith only [ih.2,gap,seg]⟩

theorem values_le (w : 0 ≤ L+R) (e : 0 < H)
    (h : ∀ p, S p → tent L R u H s p) (A : ℝ) (p : A ∈ values S s) :
    A ≤ (L+R)*H := by
  obtain ⟨z,pack⟩ := p
  apply le_of_mul_le_mul_left _ e
  have bound := (pack_bound w e h pack).2
  linarith only [bound,mul_nonneg w (sq_nonneg (H-z))]

theorem half_le (w : 0 ≤ L+R) (e : 0 < H)
    (h : ∀ p, S p → tent L R u H s p) :
    half2 S s ≤ (L+R)*H :=
  csSup_le (show (values S s).Nonempty from ⟨0,0,.empty⟩) (values_le w e h)

theorem half_eq (w : 0 ≤ L+R) (e : 0 < H)
    (h : ∀ p, S p → tent L R u H s p)
    (l : S (-L,0)) (r : S (R,0))
    {a : Plane} (ap : S a) (ay : s*a.2 = H) :
    half2 S s = (L+R)*H := by
  apply le_antisymm (half_le w e h)
  have lower : slice S s 0 (-L) R :=
    ⟨_,_,.vertex l,.vertex r,mul_zero _,mul_zero _,rfl,rfl,by linarith⟩
  have upper : slice S s H a.1 a.1 :=
    ⟨a,a,.vertex ap,.vertex ap,ay,ay,rfl,rfl,le_refl _⟩
  have pack := Pack.add (.empty) (le_refl 0) (le_of_lt e) lower upper
  have x : (L+R)*H ∈ values S s := by
    refine ⟨H,?_⟩
    rw [show (L+R)*H = 0+((R - -L)+(a.1-a.1))*(H-0) by ring]
    exact pack
  exact le_csSup (show BddAbove (values S s) from ⟨_,values_le w e h⟩) x

theorem area_sides (S : Plane → Prop) (s : ℝ) (hs : s=1 ∨ s= -1) :
    area S = (half2 S s + half2 S (-s))/2 := by
  rcases hs with rfl|rfl
  · rfl
  · unfold area;rw [neg_neg,add_comm]

#print axioms split_det
#print axioms pack_bound
#print axioms half_le
#print axioms half_eq
end
end SignedWalk.Circle.Hull
