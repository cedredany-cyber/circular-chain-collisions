import HullArea
namespace SignedWalk.Circle.Hull
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

def a : ℝ := 240
def b : ℝ := 252^2/275
def c : ℝ := 275
def R0 : ℝ := a*252/c
def T2 (γ : ℝ) := (a+b)*(c+b*(1-γ^2/8))/2

def strip (p : Plane) :=
  (|p.1| ≤ 1 ∧ |p.2| ≤ 220) ∨ (|p.1| ≤ 220 ∧ |p.2| ≤ 1)

def vertices (A B C X Y : ℝ) (V : Plane → Prop) (p : Plane) :=
  p=(0,0) ∨ p=(A,0) ∨ p=(B,0) ∨ p=(0,C) ∨ p=(X,Y) ∨ V p

def favourable (A B C Y : ℝ) := A*B < 0 ∧ C*Y < 0

variable {L R H u s A B C X Y h : ℝ} {V : Plane → Prop}

theorem strip_wall (l : 225 ≤ L) (e : 225 ≤ H) (off : |u| ≤ 1)
    {x y : ℝ} (hb : (|x| ≤ 1 ∧ y ≤ 220) ∨ (|x| ≤ 220 ∧ y ≤ 1)) :
    (L+u)*y ≤ H*(x+L) := by
  obtain ⟨ul,ur⟩ := abs_le.mp off
  have nn : 0 ≤ L+u := by linarith
  rcases hb with ⟨hx,hy⟩|⟨hx,hy⟩ <;>
    have xx : 0 ≤ x+L := by linarith [(abs_le.mp hx).1]
  · linarith only [mul_le_mul_of_nonneg_left hy nn,
      mul_le_mul_of_nonneg_right e xx,(abs_le.mp hx).1,ur,l]
  · linarith only [mul_le_mul_of_nonneg_left hy nn,
      mul_le_mul_of_nonneg_right e xx,(abs_le.mp hx).1,ur,l]

theorem strip_inside (l : 225 ≤ L) (r : 225 ≤ R) (e : 225 ≤ H) (off : |u| ≤ 1)
    (sg : s=1 ∨ s= -1) {p : Plane} (st : strip p) :
    tent L R u H s p := by
  have bound : s*p.2 ≤ |p.2| := by
    rcases sg with rfl|rfl
    · simpa using le_abs_self p.2
    · simpa using neg_le_abs p.2
  have hs : (|p.1| ≤ 1 ∧ s*p.2 ≤ 220) ∨ (|p.1| ≤ 220 ∧ s*p.2 ≤ 1) := by
    rcases st with ⟨x,y⟩|⟨x,y⟩
    · exact .inl ⟨x,bound.trans y⟩
    · exact .inr ⟨x,bound.trans y⟩
  refine ⟨?_,strip_wall l e off hs,?_⟩
  · rcases hs with h|h <;> linarith [h.2]
  · have off' : |-u| ≤ 1 := by rwa [abs_neg]
    have right := strip_wall r e off' (x := -p.1) (y:=s*p.2) (by rwa [abs_neg])
    linarith only [right]

theorem behind (l : 225 ≤ L) (r : 225 ≤ R) (e : 225 ≤ H) (off : |u| ≤ 1)
    {x y : ℝ} (hl : -L ≤ x) (hr : x ≤ R) (low : s*y ≤ 0) :
    tent L R u H s (x,y) := by
  obtain ⟨ul,ur⟩ := abs_le.mp off
  dsimp [tent]
  refine ⟨by linarith,?_,?_⟩
  · exact (mul_nonpos_of_nonneg_of_nonpos (by linarith) low).trans
      (mul_nonneg (by linarith) (by linarith))
  · exact (mul_nonpos_of_nonneg_of_nonpos (by linarith) low).trans
      (mul_nonneg (by linarith) (by linarith))

theorem apex {y : ℝ} (a : s*y = H) : tent L R u H s (u,y) := by
  dsimp [tent]
  rw [a]
  constructor
  · exact le_rfl
  · constructor <;> exact le_of_eq (by ring)

theorem inside_top (l : 225 ≤ L) (r : 225 ≤ R) (xd : |X| ≤ 1)
    (yd : s*Y ≤ b) : tent L R 0 c s (X,Y) := by
  obtain ⟨xl,xr⟩ := abs_le.mp xd
  dsimp [tent,c]
  have hl := mul_le_mul_of_nonneg_left yd (show 0 ≤ L by linarith)
  have hr := mul_le_mul_of_nonneg_left yd (show 0 ≤ R by linarith)
  unfold b at hl hr yd
  refine ⟨by linarith,?_,?_⟩ <;> linarith

structure Base (A B L R : ℝ) : Prop where
  l : 225 ≤ L
  r : 225 ≤ R
  la : -L ≤ A
  ra : A ≤ R
  lb : -L ≤ B
  rb : B ≤ R
  width : L+R ≤ a+b
  narrow : ¬ A*B < 0 → L+R = a+225
  exactBase : A*B < 0 → (L+R = a+b ∧ (-L=A ∨ -L=B) ∧ (R=A ∨ R=B))

theorem bases (ha : |A| = a) (hb : |B| = b) : ∃ L R, Base A B L R := by
  have va : A=a ∨ A= -a := (abs_eq (by norm_num [a])).mp ha
  have vb : B=b ∨ B= -b := (abs_eq (by norm_num [b])).mp hb
  rcases va with rfl|rfl <;> rcases vb with rfl|rfl
  · refine ⟨225,a,?_⟩
    constructor <;> norm_num [a,b]
  · refine ⟨b,a,?_⟩
    constructor <;> norm_num [a,b]
  · refine ⟨a,b,?_⟩
    constructor <;> norm_num [a,b]
  · refine ⟨a,225,?_⟩
    constructor <;> norm_num [a,b]

theorem directions (hc : |C| = c) : ∃ s : ℝ, (s=1 ∨ s= -1) ∧ s*C = c := by
  rcases (abs_eq (by norm_num [c])).mp hc with h|h
  · exact ⟨1,Or.inl rfl,by rw [h,one_mul]⟩
  · exact ⟨-1,Or.inr rfl,by rw [h];ring⟩

theorem height_sign (sg : s=1 ∨ s= -1) (cs : s*C=c) :
    C*Y < 0 ↔ s*Y < 0 := by
  have aux : C*Y=c*(s*Y) := by
    rw [← cs]
    rcases sg with rfl|rfl <;> ring
  unfold c at aux
  constructor <;> intro hy <;> linarith

theorem cover_top (bs : Base A B L R)
    (sg : s=1 ∨ s= -1) (cs : s*C=c)
    (xd : |X| ≤ 1) (yd : |Y| ≤ b)
    (vs : ∀ p, V p → strip p) :
    ∀ p, vertices A B C X Y V p → tent L R 0 c s p := by
  have l := bs.l
  have r := bs.r
  have e : (225:ℝ) ≤ c := by norm_num [c]
  have off : |(0:ℝ)| ≤ 1 := by norm_num
  rintro p (rfl|rfl|rfl|rfl|rfl|v)
  · exact behind l r e off (by linarith) (by linarith) (by simp)
  · exact behind l r e off bs.la bs.ra (by simp)
  · exact behind l r e off bs.lb bs.rb (by simp)
  · exact apex cs
  · apply inside_top l r xd
    rcases sg with rfl|rfl <;> linarith [(abs_le.mp yd).1,(abs_le.mp yd).2]
  · exact strip_inside l r e off sg (vs p v)

theorem cover_bottom (bs : Base A B L R)
    (sg : s=1 ∨ s= -1) (cs : s*C=c)
    (xd : |X| ≤ 1) (vs : ∀ p, V p → strip p)
    (e : 225 ≤ H) (off : |u| ≤ 1) (alt : s*Y < 0 → u=X ∧ H=|Y|) :
    ∀ p, vertices A B C X Y V p → tent L R u H (-s) p := by
  have l := bs.l
  have r := bs.r
  rintro p (rfl|rfl|rfl|rfl|rfl|v)
  · exact behind l r e off (by linarith) (by linarith) (by simp)
  · exact behind l r e off bs.la bs.ra (by simp)
  · exact behind l r e off bs.lb bs.rb (by simp)
  · exact behind l r e off (by linarith) (by linarith)
      (by unfold c at cs; linarith)
  · by_cases hf : s*Y < 0
    · obtain ⟨rfl,rfl⟩ := alt hf
      apply apex
      rcases sg with rfl|rfl
      · rw [abs_of_neg (by linarith : Y < 0)];ring
      · rw [abs_of_pos (by linarith : 0 < Y)];ring
    · exact behind l r e off (by linarith [(abs_le.mp xd).1])
        (by linarith [(abs_le.mp xd).2]) (by linarith)
  · apply strip_inside l r e off _ (vs p v)
    rcases sg with rfl|rfl <;> simp

#print axioms strip_inside
#print axioms bases
#print axioms cover_top
#print axioms cover_bottom
end
end SignedWalk.Circle.Hull
