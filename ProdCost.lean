/-
Integer operations used to generate a single column. A binary gate records
both operands. Each gate costs one operation, including subtraction from zero.
During assembly the trace is stored in reverse execution order.
-/
import BitRotCode
namespace SignedWalk.Circle.Radix.Size.ProdCost
set_option autoImplicit false
set_option maxHeartbeats 1800000

inductive Tag | add | sub | mul
deriving Repr, DecidableEq

structure Gate where
  tag : Tag
  a : ℤ
  b : ℤ
deriving Repr, DecidableEq

def Gate.out (g : Gate) : ℤ :=
  match g.tag with
  | .add => g.a + g.b
  | .sub => g.a - g.b
  | .mul => g.a * g.b

def Gate.fits (g : Gate) (B : ℕ) :=
  |g.a| ≤ (B:ℤ) ∧ |g.b| ≤ (B:ℤ) ∧ |g.out| ≤ (B:ℤ)

def Safe (l : List Gate) (B : ℕ) := ∀ g ∈ l, g.fits B

variable {B D T : ℕ} {l r : List Gate}

lemma Safe.inc (h : Safe l D) (hle : D ≤ B) : Safe l B := by
  intro g hg
  have hh : (D:ℤ) ≤ B := by exact_mod_cast hle
  obtain ⟨x,y,z⟩ := h g hg
  exact ⟨x.trans hh,y.trans hh,z.trans hh⟩

lemma Safe.join (h : Safe l D) (k : Safe r D) : Safe (l ++ r) D := by
  intro g hg
  exact (List.mem_append.mp hg).elim (h g) (k g)

lemma Safe.cons {g : Gate} (h : g.fits D) (k : Safe l D) : Safe (g :: l) D := by
  intro a ha
  rcases List.mem_cons.mp ha with rfl|ha
  · exact h
  · exact k _ ha

lemma safe_nil (D : ℕ) : Safe [] D := by simp [Safe]

structure Triple where
  x : ℤ
  y : ℤ
  d : ℤ
deriving Repr, DecidableEq

structure Batch where
  v : Triple
  rev : List Gate
deriving Repr, DecidableEq

def Triple.Rep (p : Triple) (z : State) (D : ℕ) : Prop :=
  0 < D ∧ p.d = (D:ℤ) ∧ (D:ℝ)*z.val.1 = p.x ∧ (D:ℝ)*z.val.2 = p.y

def Batch.Valid (u : Batch) (z : State) (D : ℕ) : Prop :=
  u.v.Rep z D ∧ Safe u.rev D

variable {p q : Triple} {a b : State} {u w : Batch}

lemma Triple.Rep.limits (h : p.Rep a D) :
    |p.x| ≤ (D:ℤ) ∧ |p.y| ≤ (D:ℤ) ∧ |p.d| ≤ (D:ℤ) := by
  obtain ⟨_,hd,hx,hy⟩ := h
  have hz : Coords D a := ⟨⟨p.x,hx⟩,⟨p.y,hy⟩⟩
  obtain ⟨x,y,h1,h2,_,h3,h4⟩ := hz.height
  have ex : p.x = x := Int.cast_injective (α:=ℝ) (hx.symm.trans h1)
  have ey : p.y = y := Int.cast_injective (α:=ℝ) (hy.symm.trans h2)
  rw [ex,ey,hd]
  exact ⟨h3,h4,by simp⟩

def seed (v u : ℕ) : Batch :=
  let vv : Gate := ⟨.mul,v,v⟩
  let uu : Gate := ⟨.mul,u,u⟩
  let uv : Gate := ⟨.mul,u,v⟩
  let d : Gate := ⟨.add,vv.out,uu.out⟩
  let x : Gate := ⟨.sub,vv.out,uu.out⟩
  let y : Gate := ⟨.add,uv.out,uv.out⟩
  ⟨⟨x.out,y.out,d.out⟩,[y,x,d,uv,uu,vv]⟩

theorem seed_valid (p : ℕ) (hd : 0 < D) :
    (seed D p).Valid (Radix.half ((p:ℝ)/D)) (D^2+p^2) := by
  have d : 0 < (D:ℝ) := by exact_mod_cast hd
  refine ⟨⟨by positivity,?_,?_,?_⟩,?_⟩
  · simp [seed,Gate.out,pow_two]
  · dsimp [seed,Gate.out,Radix.half]
    push_cast
    field_simp
  · dsimp [seed,Gate.out,Radix.half]
    push_cast
    field_simp
    ring
  · intro g hg
    have vd : (1:ℤ) ≤ D := by exact_mod_cast hd
    have up : (0:ℤ) ≤ p := Nat.cast_nonneg _
    have dp : (p:ℤ) ≤ p*D := by nlinarith
    simp only [seed,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp only [Gate.fits,Gate.out,Nat.cast_add,Nat.cast_pow,abs_le] <;>
      (repeat' apply And.intro)
    all_goals nlinarith [sq_nonneg ((D:ℤ)-p),sq_nonneg ((D:ℤ)+p)]

/-- Four products and two sums on the numerators, plus one product for the denominator. -/
def combine (p q : Triple) : Batch :=
  let xx : Gate := ⟨.mul,p.x,q.x⟩
  let yy : Gate := ⟨.mul,p.y,q.y⟩
  let xy : Gate := ⟨.mul,p.x,q.y⟩
  let yx : Gate := ⟨.mul,p.y,q.x⟩
  let x : Gate := ⟨.sub,xx.out,yy.out⟩
  let y : Gate := ⟨.add,yx.out,xy.out⟩
  let d : Gate := ⟨.mul,p.d,q.d⟩
  ⟨⟨x.out,y.out,d.out⟩,[d,y,x,yx,xy,yy,xx]⟩

lemma rep_combine (h : p.Rep a D) (k : q.Rep b T) :
    (combine p q).v.Rep (a*b) (D*T) := by
  obtain ⟨hd,h1,hx,hy⟩ := h
  obtain ⟨ht,h2,hu,hv⟩ := k
  change (combine p q).v.Rep (act a b) (D*T)
  refine ⟨Nat.mul_pos hd ht,by simp [combine,Gate.out,h1,h2],?_,?_⟩ <;>
    dsimp [combine,Gate.out,act] <;> push_cast <;>
    rw [← hx, ← hy, ← hu, ← hv] <;> ring

lemma gate_mul {x y : ℤ} (hx : |x| ≤ (D:ℤ)) (hy : |y| ≤ (T:ℤ))
    (hd : 0 < D) (ht : 0 < T) :
    (Gate.mk .mul x y).fits (D*T) := by
  have hh : D ≤ D*T := Nat.le_mul_of_pos_right D ht
  have hk : T ≤ D*T := Nat.le_mul_of_pos_left T hd
  refine ⟨hx.trans (by exact_mod_cast hh),hy.trans (by exact_mod_cast hk),?_⟩
  change |x*y| ≤ _
  rw [abs_mul,Nat.cast_mul]
  exact mul_le_mul hx hy (abs_nonneg _) (Nat.cast_nonneg _)

theorem combine_valid (h : p.Rep a D) (k : q.Rep b T) :
    (combine p q).Valid (a*b) (D*T) := by
  have hr := rep_combine h k
  have xx := gate_mul h.limits.1 k.limits.1 h.1 k.1
  have yy := gate_mul h.limits.2.1 k.limits.2.1 h.1 k.1
  have xy := gate_mul h.limits.1 k.limits.2.1 h.1 k.1
  have yx := gate_mul h.limits.2.1 k.limits.1 h.1 k.1
  have dd := gate_mul h.limits.2.2 k.limits.2.2 h.1 k.1
  refine ⟨hr,?_⟩
  dsimp only [combine]
  exact Safe.cons dd (Safe.cons ⟨yx.2.2,xy.2.2,hr.limits.2.1⟩
    (Safe.cons ⟨xx.2.2,yy.2.2,hr.limits.1⟩
      (Safe.cons yx (Safe.cons xy (Safe.cons yy (Safe.cons xx (safe_nil _)))))))

def Batch.merge (u w : Batch) : Batch :=
  let z := combine u.v w.v
  ⟨z.v,z.rev ++ u.rev ++ w.rev⟩

lemma Batch.Valid.merge (h : u.Valid a D) (k : w.Valid b T) :
    (u.merge w).Valid (a*b) (D*T) := by
  have c := combine_valid h.1 k.1
  exact ⟨c.1,(c.2.join (h.2.inc (Nat.le_mul_of_pos_right D k.1.1))).join
    (k.2.inc (Nat.le_mul_of_pos_left T h.1.1))⟩

lemma merge_length (u w : Batch) :
    (u.merge w).rev.length = 7 + u.rev.length + w.rev.length := by
  simp only [Batch.merge,List.length_append]
  rfl

#print axioms seed_valid
#print axioms combine_valid
end SignedWalk.Circle.Radix.Size.ProdCost

