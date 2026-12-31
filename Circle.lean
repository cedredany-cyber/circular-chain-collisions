module

/-
Real coordinates for the metric theorem. Unit radius and normalized distances.
-/
public import SignedWalk
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section
namespace SignedWalk.Circle
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
abbrev Plane := ℝ × ℝ

def d (p q : Plane) := Real.sqrt ((p.1-q.1)^2 + (p.2-q.2)^2)

lemma square (p q : Plane) : d p q ^ 2 = (p.1-q.1)^2 + (p.2-q.2)^2 :=
  Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))

lemma deq (p q : Plane) (x : ℝ) (hx : 0 ≤ x)
    (h : (p.1-q.1)^2 + (p.2-q.2)^2 = x^2) : d p q = x := by
  unfold d
  rw [h, Real.sqrt_sq hx]

lemma pos (p q : Plane) : 0 ≤ d p q := Real.sqrt_nonneg _

lemma symm (p q : Plane) : d p q = d q p := by
  apply deq _ _ _ (pos _ _)
  rw [square]
  ring

lemma triangle (p q r : Plane) : d p r ≤ d p q + d q r := by
  let a := (p.1-q.1)
  let b := (p.2-q.2)
  let c := (q.1-r.1)
  let z := (q.2-r.2)
  have bd : a*c + b*z ≤ d p q * d q r := by
    have h : (d p q * d q r)^2 = (a*c + b*z)^2 + (a*z - b*c)^2 := by
      rw [mul_pow,square,square]
      unfold a b c z
      ring
    nlinarith only [h, sq_nonneg (a*z-b*c), mul_nonneg (pos p q) (pos q r)]
  have l : d p r ^ 2 ≤ (d p q + d q r)^2 := by
    rw [add_sq,square,square,square]
    unfold a b c z at bd
    linarith
  nlinarith only [l,add_nonneg (pos p q) (pos q r)]

def ambient : Gauge Plane where
  d := d
  self := by intro x; simp [d]
  symm := symm
  tri := triangle

def mid (x y : Plane) : Plane := ((x.1+y.1)/2, (x.2+y.2)/2)

lemma half (x y : Plane) (e : ℝ) (a : ambient.d x y ≤ 2*e) :
    ambient.d x (mid x y) ≤ e ∧ ambient.d y (mid x y) ≤ e := by
  change d x y ≤ 2 * e at a
  change d x (mid x y) ≤ e ∧ d y (mid x y) ≤ e
  have v : d x (mid x y) = d x y / 2 := by
    apply deq _ _ _ (div_nonneg (pos x y) (by norm_num))
    rw [div_pow,square]
    unfold mid
    dsimp
    ring
  have w : d y (mid x y) = d x y / 2 := by
    apply deq _ _ _ (div_nonneg (pos x y) (by norm_num))
    rw [div_pow,square]
    unfold mid
    dsimp
    ring
  constructor <;> linarith

abbrev State := {p : Plane // p.1^2+p.2^2=1}
def start : State := ⟨(1,0),by norm_num⟩
def J : State := ⟨(0,1),by norm_num⟩
def bar (p : State) : State := ⟨(p.val.1,-p.val.2),by simpa using p.property⟩
def act (p q : State) : State :=
  ⟨(p.val.1*q.val.1-p.val.2*q.val.2,p.val.2*q.val.1+p.val.1*q.val.2),by
    dsimp
    calc
      _ = (p.val.1^2+p.val.2^2)*(q.val.1^2+q.val.2^2) := by ring
      _ = 1 := by rw [p.property,q.property,one_mul]⟩

def ds (x y : State) := d x.val y.val
def arc : Gauge State where
  d := ds
  self := by intro x; exact ambient.self _
  symm := by intro x y; exact symm _ _
  tri := by intro x y z; exact triangle _ _ _

lemma op (x y : State) : act x y = act y x := by
  apply Subtype.ext
  apply Prod.ext <;> dsimp [act] <;> ring

lemma iso (t x y : State) : ds (act t x) (act t y) = ds x y := by
  unfold ds
  apply deq _ _ _ (pos _ _)
  rw [square]
  dsimp [act]
  linarith only [congrArg (fun u : ℝ => ((x.val.1-y.val.1)^2+(x.val.2-y.val.2)^2) * u) t.property]

lemma reflected (x y : State) : ds (bar x) (bar y) = ds x y := by
  unfold ds
  apply deq _ _ _ (pos _ _)
  rw [square]
  dsimp [bar]
  ring

lemma inverse (t x : State) : act (bar t) (act t x) = x := by
  apply Subtype.ext
  apply Prod.ext <;> dsimp [act,bar]
  · linarith only [congrArg (fun u : ℝ => x.val.1 * u) t.property]
  · linarith only [congrArg (fun u : ℝ => x.val.2 * u) t.property]

lemma barbar (x : State) : bar (bar x) = x := by
  apply Subtype.ext
  simp [bar]

lemma pair (t x : State) : ds x (act t (act t x)) = 2*|t.val.2| := by
  rw [← iso (bar t), inverse, op (bar t), op t x, iso]
  apply deq _ _ _ (mul_nonneg (by norm_num) (abs_nonneg _))
  rw [mul_pow,sq_abs]
  dsimp [bar]
  ring

def sense (t : State) (s : Bool) : State := if s then t else bar t

lemma twist (t x : State) (s : Bool) :
    act (sense t (!s)) (bar x) = bar (act (sense t s) x) := by
  cases s <;> apply Subtype.ext <;> apply Prod.ext <;> simp [sense,bar,act] <;> ring

def spins (z : State) (t : ℕ → State) : Model State where
  metric := arc
  start := start
  radius := |z.val.2|
  q := fun b => act (sense z b)
  turn := fun i b => act (sense (t i) b)
  mirror := bar
  budget := fun i => ds (t i) z
  qdist := by intro b x y; exact iso _ _ _
  cancel := by
    intro b x
    cases b
    · simpa [sense,barbar] using inverse (bar z) x
    · exact inverse z x
  opposite := by
    intro b x
    cases b
    · simpa [sense,bar,arc] using pair (bar z) x
    · exact pair z x
  defect := by
    intro i b x
    change ds _ _ ≤ ds _ _
    rw [op _ x,op _ x,iso]
    cases b
    · exact le_of_eq (reflected _ _)
    · exact le_rfl
  nonneg := fun i => pos _ _
  invol := barbar
  fixed := by apply Subtype.ext; simp [bar,start]
  conjugate := fun _ b x => twist _ _ b

def shift (v x : Plane) : Plane := (x.1+v.1,x.2+v.2)

def view (z : State) (t : ℕ → State) (v : Plane) : Frame (spins z t) ambient where
  f := fun x => shift v x.val
  inj := by
    intro x y he
    apply Subtype.ext
    simpa [shift,Prod.ext_iff] using he
  iso := by
    intro x y
    change d _ _ = d _ _
    simp [d,shift]

end
end SignedWalk.Circle
