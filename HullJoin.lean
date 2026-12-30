import HullFan
namespace SignedWalk.Circle.Hull
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

/-!
The polar coordinates are functions supported on the first k indices.
The algebra of the join works even without a dimension restriction.
-/
def vmix (t : ℝ) (x y : Vec) : Vec := fun i => (1-t)*x i+t*y i
def noVec : Vec := fun _ => 0
def noPoint : Plane := (0,0)

inductive vHull (P : Vec → Prop) : Vec → Prop
| vertex {a} : P a → vHull P a
| join {a b t} : vHull P a → vHull P b → 0 ≤ t → t ≤ 1 → vHull P (vmix t a b)

inductive full (P : Vec → Prop) (S : Plane → Prop) : Plane → Vec → Prop
| plane {p} : S p → full P S p noVec
| pole {a} : P a → full P S noPoint a
| join {p q a b t} : full P S p a → full P S q b → 0 ≤ t → t ≤ 1 →
    full P S (blend t p q) (vmix t a b)

def contract (t : ℝ) (p : Plane) : Plane := (t*p.1,t*p.2)
def contractV (t : ℝ) (a : Vec) : Vec := fun i => t*a i
def Join (P : Vec → Prop) (K : Plane → Prop) (x : Plane) (y : Vec) :=
  ∃ t p a, 0 ≤ t ∧ t ≤ 1 ∧ K p ∧ vHull P a ∧ x=contract t p ∧ y=contractV (1-t) a

lemma weights {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∃ t, 0 ≤ t ∧ t ≤ 1 ∧ (a+b)*(1-t)=a ∧ (a+b)*t=b := by
  by_cases z : a+b=0
  · exact ⟨0, le_rfl,by norm_num,by linarith,by linarith⟩
  have pos : 0 < a+b := lt_of_le_of_ne (add_nonneg ha hb) (Ne.symm z)
  have h : (a+b)*(b/(a+b))=b := mul_div_cancel₀ _ z
  exact ⟨b/(a+b),div_nonneg hb pos.le,(div_le_iff₀ pos).mpr (by linarith),by linarith,h⟩

lemma wt_blend {s t r w : ℝ} (p q : Plane)
    (a : w*(1-r)=(1-s)*(t)) {u : ℝ} (b : w*r=s*u) :
    blend s (contract t p) (contract u q) = contract w (blend r p q) := by
  apply Prod.ext <;> dsimp [blend,contract]
  · linarith only [congrArg (fun v => v*p.1) a,congrArg (fun v => v*q.1) b]
  · linarith only [congrArg (fun v => v*p.2) a,congrArg (fun v => v*q.2) b]

lemma wt_vmix {s t r w : ℝ} (p q : Vec)
    (a : w*(1-r)=(1-s)*(t)) {u : ℝ} (b : w*r=s*u) :
    vmix s (contractV t p) (contractV u q) = contractV w (vmix r p q) := by
  funext i
  dsimp [vmix,contractV]
  linarith only [congrArg (fun v => v*p i) a,congrArg (fun v => v*q i) b]

variable {P : Vec → Prop} {S : Plane → Prop}
theorem forward {x : Plane} {y : Vec} (orig : hull S noPoint) (zero : vHull P noVec)
    (h : full P S x y) : Join P (hull S) x y := by
  induction h with
  | @plane p hp =>
    exact ⟨1,p,noVec,by norm_num,le_rfl,.vertex hp,zero,by simp [contract],by
      funext i; simp [noVec,contractV]⟩
  | @pole a ha =>
    exact ⟨0,noPoint,a,le_rfl,by norm_num,orig,.vertex ha,by simp [contract,noPoint],by
      funext i; simp [contractV]⟩
  | @join x y a b s _ _ s0 s1 f g =>
    obtain ⟨t,p,j,t0,t1,hp,hj,rfl,rfl⟩ := f
    obtain ⟨u,q,l,u0,u1,hq,hl,rfl,rfl⟩ := g
    have e := mul_nonneg (sub_nonneg.mpr s1) t0
    have e' := mul_nonneg s0 u0
    have d := mul_nonneg (sub_nonneg.mpr s1) (sub_nonneg.mpr t1)
    have d' := mul_nonneg s0 (sub_nonneg.mpr u1)
    obtain ⟨r,r0,r1,ra,rb⟩ := weights e e'
    obtain ⟨v,v0,v1,va,vb⟩ := weights d d'
    refine ⟨(1-s)*t+s*u,_,_,add_nonneg e e',by linarith only [d,d'],
      .join hp hq r0 r1,.join hj hl v0 v1,wt_blend p q ra rb,?_⟩
    rw [show 1-((1-s)*t+s*u)=(1-s)*(1-t)+s*(1-u) by ring]
    exact wt_vmix j l va vb

theorem planeH {x : Plane} (h : hull S x) : full P S x noVec := by
  induction h with
  | vertex p => exact .plane p
  | @join p q t _ _ h h' a b =>
    have e : vmix t noVec noVec = noVec := by funext i; simp [vmix,noVec]
    simpa only [e] using full.join a b h h'

theorem poleH {y : Vec} (h : vHull P y) : full P S noPoint y := by
  induction h with
  | vertex p => exact .pole p
  | @join p q t _ _ h h' a b =>
    have e : blend t noPoint noPoint = noPoint := by simp [blend,noPoint]
    simpa only [e] using full.join a b h h'

theorem full_iff {x : Plane} {y : Vec} (orig : hull S noPoint) (zero : vHull P noVec) :
    full P S x y ↔ Join P (hull S) x y := by
  refine ⟨forward orig zero,?_⟩
  rintro ⟨t,p,a,t0,t1,hp,ha,rfl,rfl⟩
  have e : blend t noPoint p = contract t p := by simp [blend,noPoint,contract]
  have f : vmix t a noVec = contractV (1-t) a := by funext i; simp [vmix,noVec,contractV]
  rw [← e,← f]
  exact .join (poleH ha) (planeH hp) t0 t1

variable {L R H K s u v : ℝ} {x : Plane} {y : Vec}

theorem projected (h : Join P (Triangle L R u H s) x y)
    (l : 0 ≤ L) (r : 0 ≤ R) (ht : 0 ≤ H) : Triangle L R u H s x := by
  obtain ⟨t,p,a,t0,t1,⟨b,top,left,right⟩,_,rfl,rfl⟩ := h
  dsimp [Triangle,tent,contract]
  have z := sub_nonneg.mpr t1
  refine ⟨?_,?_,?_,?_⟩
  · linarith only [mul_nonneg t0 b]
  · linarith only [mul_le_mul_of_nonneg_left top t0,mul_nonneg z ht]
  · linarith only [mul_le_mul_of_nonneg_left left t0,mul_nonneg z (mul_nonneg ht l)]
  · linarith only [mul_le_mul_of_nonneg_left right t0,mul_nonneg z (mul_nonneg ht r)]

theorem join_boundary (l : 0 ≤ L) (r : 0 ≤ R) (ht : 0 < H)
    (left : Join P (Triangle L 0 u H s) x y) (right : Join P (Triangle 0 R u H s) x y) :
    H*x.1 = u*(s*x.2) :=
  sector_boundary (projected left l le_rfl ht.le) (projected right le_rfl r ht.le)

theorem join_horizontal (sg : s=1 ∨ s= -1)
    {A B : ℝ}
    (upper : Join P (Triangle L R u H s) x y)
    (lower : Join P (Triangle A B v K (-s)) x y) : x.2=0 := by
  have side {s L R H u : ℝ} (h : Join P (Triangle L R u H s) x y) : 0 ≤ s*x.2 := by
    obtain ⟨t,p,a,t0,t1,⟨b,_⟩,_,rfl,rfl⟩ := h
    dsimp [contract]
    linarith only [mul_nonneg t0 b]
  have a := side upper
  have b := side lower
  rcases sg with rfl|rfl <;> linarith

def four (P : Vec → Prop) (L R u H v K s : ℝ) (x : Plane) (y : Vec) :=
  (Join P (Triangle L 0 u H s) x y ∨ Join P (Triangle 0 R u H s) x y) ∨
  (Join P (Triangle L 0 v K (-s)) x y ∨ Join P (Triangle 0 R v K (-s)) x y)

theorem distribute {A B : Plane → Prop} :
    Join P (fun p => A p ∨ B p) x y ↔ Join P A x y ∨ Join P B x y := by
  constructor
  · rintro ⟨t,p,a,h,k,c|c,e,f,g⟩
    · exact .inl ⟨t,p,a,h,k,c,e,f,g⟩
    · exact .inr ⟨t,p,a,h,k,c,e,f,g⟩
  · rintro (⟨t,p,a,h,k,c,e,f,g⟩|⟨t,p,a,h,k,c,e,f,g⟩)
    · exact ⟨t,p,a,h,k,.inl c,e,f,g⟩
    · exact ⟨t,p,a,h,k,.inr c,e,f,g⟩

theorem join_four (l : 0 ≤ L) (r : 0 ≤ R) :
    Join P (diamond L R u H v K s) x y ↔ four P L R u H v K s x y := by
  have e : diamond L R u H v K s = fun p =>
      (Triangle L 0 u H s p ∨ Triangle 0 R u H s p) ∨
      (Triangle L 0 v K (-s) p ∨ Triangle 0 R v K (-s) p) :=
    funext fun p => propext (diamond_split l r p)
  rw [e,distribute,distribute,distribute]
  rfl

theorem lift_exact (l : 0 ≤ L) (r : 0 ≤ R) (orig : hull S noPoint)
    (zero : vHull P noVec) (exactHull : ∀ p, hull S p ↔ diamond L R u H v K s p) :
    full P S x y ↔ four P L R u H v K s x y := by
  have e : hull S = diamond L R u H v K s := funext fun p => propext (exactHull p)
  rw [full_iff orig zero,e,join_four l r]

theorem lift_cover (l : 0 ≤ L) (r : 0 ≤ R) (orig : hull S noPoint)
    (zero : vHull P noVec) (outer : ∀ p, hull S p → diamond L R u H v K s p)
    (h : full P S x y) : four P L R u H v K s x y := by
  obtain ⟨t,p,a,h,k,hp,b,e,f⟩ := forward orig zero h
  exact (join_four l r).mp ⟨t,p,a,h,k,outer p hp,b,e,f⟩

#print axioms full_iff
#print axioms join_boundary
#print axioms join_horizontal
#print axioms lift_exact
#print axioms lift_cover
end
end SignedWalk.Circle.Hull
