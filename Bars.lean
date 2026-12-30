/-
Geometric realization of signed walks at arbitrary scale.
-/
import Circle

namespace SignedWalk.Circle.Bars
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

def O : Plane := (0,0)
def scale (R : ℝ) (p : Plane) : Plane := (R*p.1, R*p.2)
def embed (R : ℝ) (x : State) : Plane := scale R x.val
def chord (t : State) := ds start t

theorem d_scale {R : ℝ} (hR : 0 ≤ R) (p q : Plane) :
    d (scale R p) (scale R q) = R * d p q := by
  apply deq _ _ _ (mul_nonneg hR (pos _ _))
  rw [mul_pow,square]
  dsimp [scale]
  ring

theorem d_embed {R : ℝ} (hR : 0 ≤ R) (x y : State) :
    d (embed R x) (embed R y) = R * ds x y := d_scale hR x.val y.val

theorem radius {R : ℝ} (hR : 0 ≤ R) (x : State) : d O (embed R x) = R := by
  apply deq _ _ _ hR
  dsimp [O,embed,scale]
  linarith only [congrArg (fun u : ℝ => R^2*u) x.property]

theorem embed_inj {R : ℝ} (hR : 0 < R) {x y : State} (h : embed R x = embed R y) :
    x = y := by
  apply Subtype.ext
  apply Prod.ext
  · exact mul_left_cancel₀ hR.ne' (congrArg Prod.fst h)
  · exact mul_left_cancel₀ hR.ne' (congrArg Prod.snd h)

theorem radial_iff {R : ℝ} (hR : 0 < R) (p : Plane) :
    d O p = R ↔ ∃ x : State, p = embed R x := by
  constructor
  · intro h
    have hu : p.1^2+p.2^2 = R^2 := by
      have hh := square O p
      rw [h] at hh
      dsimp [O] at hh
      linarith
    have hdiv : (p.1/R)^2+(p.2/R)^2=1 := by
      rw [div_pow,div_pow,← add_div,hu,div_self (pow_ne_zero _ hR.ne')]
    refine ⟨⟨(p.1/R,p.2/R),hdiv⟩, ?_⟩
    simp [embed,scale,mul_div_cancel₀ _ hR.ne']
  · rintro ⟨x,rfl⟩
    exact radius hR.le x

@[simp] theorem act_start (x : State) : act x start = x := by
  apply Subtype.ext
  simp [act,start]

@[simp] theorem bar_act (x : State) : act (bar x) x = start := by
  simpa only [act_start] using inverse x start

theorem chord_sq (t : State) : chord t ^ 2 = 2 - 2*t.val.1 := by
  unfold chord ds
  rw [square]
  dsimp [start]
  linarith only [t.property]

theorem sq_nonneg_eq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a^2=b^2) :
    a = b := by
  rcases mul_eq_zero.mp (show (a-b)*(a+b)=0 by linarith only [h]) with h0|h0 <;> linarith

theorem chord_iff (u t : State) : chord u = chord t ↔ ∃ b, u=sense t b := by
  constructor
  · intro h
    have hu := chord_sq u
    rw [h] at hu
    have hx : u.val.1 = t.val.1 := by linarith only [hu,chord_sq t]
    have hn := u.property
    rw [hx] at hn
    have hmul : (u.val.2-t.val.2)*(u.val.2+t.val.2)=0 := by
      linarith only [hn,t.property]
    rcases mul_eq_zero.mp hmul with h0|h0
    · exact ⟨true,Subtype.ext (Prod.ext hx (sub_eq_zero.mp h0))⟩
    · exact ⟨false,Subtype.ext (Prod.ext hx (eq_neg_of_add_eq_zero_left h0))⟩
  · rintro ⟨b,rfl⟩
    cases b
    · have h : bar start = start := by apply Subtype.ext; simp [bar,start]
      change ds start (bar t) = ds start t
      simpa only [h] using reflected start t
    · rfl

theorem step_iff (x y t : State) :
    ds x y = chord t ↔ ∃ b, y=act (sense t b) x := by
  rw [← iso (bar x),bar_act,← show chord (act (bar x) y) = ds start (act (bar x) y) from rfl,
    chord_iff]
  constructor
  · rintro ⟨b,hb⟩
    have hh := congrArg (act x) hb
    have h' := inverse (bar x) y
    rw [barbar] at h'
    rw [h',op] at hh
    exact ⟨b,hh⟩
  · rintro ⟨b,rfl⟩
    exact ⟨b,by rw [op _ x,inverse]⟩

theorem step_unique (x t : State) (ht : t.val.2 ≠ 0) {b c : Bool}
    (h : act (sense t b) x = act (sense t c) x) : b = c := by
  rw [op _ x,op _ x] at h
  have hh := congrArg (act (bar x)) h
  rw [inverse,inverse] at hh
  have he := congrArg (fun q : State => q.val.2) hh
  cases b <;> cases c
  · rfl
  · simp [sense,bar] at he; exact False.elim (ht (by linarith))
  · simp [sense,bar] at he; exact False.elim (ht (by linarith))
  · rfl

theorem assoc (u v w : State) : act u (act v w) = act (act u v) w := by
  apply Subtype.ext
  apply Prod.ext <;> dsimp [act] <;> ring

theorem swap (u v w : State) : act u (act v w) = act v (act u w) := by
  rw [assoc,op u v,← assoc]

/-- A list of purely metric equations in a fixed gauge. Values after m are immaterial. -/
def Chain (R : ℝ) (o : State) (t : ℕ → State) (m : ℕ) (p : ℕ → Plane) : Prop :=
  p 0 = embed R o ∧
  (∀ i ≤ m, d O (p i) = R) ∧
  (∀ i < m, d (p i) (p (i+1)) = R * chord (t i))

theorem move_iff {R : ℝ} (hR : 0 < R) (x t : State) (q : Plane) :
    d O q = R ∧ d (embed R x) q = R * chord t ↔
      ∃ b, q = embed R (act (sense t b) x) := by
  constructor
  · rintro ⟨hq,h⟩
    obtain ⟨y,rfl⟩ := (radial_iff hR q).mp hq
    rw [d_embed hR.le] at h
    obtain ⟨b,rfl⟩ := (step_iff x y t).mp (mul_left_cancel₀ hR.ne' h)
    exact ⟨b,rfl⟩
  · rintro ⟨b,rfl⟩
    rw [d_embed hR.le,(step_iff x _ t).mpr ⟨b,rfl⟩]
    exact ⟨radius hR.le _,rfl⟩

theorem chain_iff {R : ℝ} (hR : 0 < R) (o : State) (t : ℕ → State) (m : ℕ)
    (p : ℕ → Plane) :
    Chain R o t m p ↔ ∃ s : Word, ∀ i ≤ m, p i = embed R (act o (walk (spins J t) s i)) := by
  constructor
  · rintro ⟨h0,hr,hd⟩
    have choices : ∀ i : ℕ, ∃ b : Bool, i < m → ∀ x : State, p i = embed R x →
        p (i+1) = embed R (act (sense (t i) b) x) := by
      intro i
      by_cases hi : i < m
      · obtain ⟨x,hx⟩ := (radial_iff hR _).mp (hr i hi.le)
        obtain ⟨b,hb⟩ := (move_iff hR x (t i) (p (i+1))).mp
          ⟨hr _ hi, by rw [← hx]; exact hd i hi⟩
        refine ⟨b,fun _ y hy => ?_⟩
        rw [← embed_inj hR (hx.symm.trans hy)]
        exact hb
      · exact ⟨false,fun h => False.elim (hi h)⟩
    obtain ⟨s,hs⟩ := Classical.axiomOfChoice choices
    refine ⟨s,?_⟩
    intro i hi
    induction i with
    | zero => change p 0 = embed R (act o start); rwa [act_start]
    | succ i ih =>
      change p (i+1) = embed R (act o (act (sense (t i) (s i)) (walk (spins J t) s i)))
      rw [swap]
      exact hs i hi _ (ih (Nat.le_of_succ_le hi))
  · rintro ⟨s,hs⟩
    refine ⟨?_,?_,?_⟩
    · rw [hs 0 (Nat.zero_le m)]
      change embed R (act o start) = _
      rw [act_start]
    · intro i hi
      rw [hs i hi,radius hR.le]
    · intro i hi
      rw [hs i hi.le,hs (i+1) hi,d_embed hR.le,iso]
      exact congrArg (fun u => R * u) ((step_iff _ _ (t i)).mpr ⟨s i,rfl⟩)

theorem chain_unique {R : ℝ} (hR : 0 < R) (o : State) (t : ℕ → State) (m : ℕ)
    (ht : ∀ i < m, (t i).val.2 ≠ 0) (s u : Word)
    (hs : ∀ i ≤ m, embed R (act o (walk (spins J t) s i)) =
                       embed R (act o (walk (spins J t) u i))) :
    ∀ i < m, s i = u i := by
  have he : ∀ i ≤ m, walk (spins J t) s i = walk (spins J t) u i := by
    intro i hi
    have hh := congrArg (act (bar o)) (embed_inj hR (hs i hi))
    rwa [inverse,inverse] at hh
  intro i hi
  have h := he (i+1) hi
  change act (sense (t i) (s i)) (walk (spins J t) s i) =
         act (sense (t i) (u i)) (walk (spins J t) u i) at h
  rw [he i hi.le] at h
  exact step_unique _ _ (ht i hi) h

/-- Two arbitrary positive radii. -/
theorem cosine_sq (R S : ℝ) (x y : State) :
    d (embed R x) (embed S y)^2 = (R-S)^2 + R*S*(ds x y)^2 := by
  unfold ds
  rw [square,square]
  dsimp [embed,scale]
  linarith only [congrArg (fun u : ℝ => (R^2-R*S)*u) x.property,
    congrArg (fun u : ℝ => (S^2-R*S)*u) y.property]

theorem right_iff {R S L : ℝ} (hR : 0 < R) (hS : 0 < S)
    (hL : 0 ≤ L) (hp : L^2=R^2+S^2) (x y : State) :
    d (embed R x) (embed S y) = L ↔ ∃ b, y=act (sense J b) x := by
  have hj : (chord J)^2=2 := by rw [chord_sq]; norm_num [J]
  have h := cosine_sq R S x y
  rw [← step_iff]
  constructor
  · intro h0
    rw [h0] at h
    apply sq_nonneg_eq (a := ds x y) (b := chord J) (pos _ _) (pos _ _)
    rw [hj]
    apply mul_left_cancel₀ (mul_pos hR hS).ne'
    linarith only [h,hp]
  · intro h0
    rw [h0,hj] at h
    exact sq_nonneg_eq (pos _ _) hL (by linarith only [h,hp])

theorem right_radial_iff {R S L : ℝ} (hR : 0 < R) (hS : 0 < S)
    (hL : 0 ≤ L) (hp : L^2=R^2+S^2) (x : State) (q : Plane) :
    d O q = S ∧ d (embed R x) q = L ↔ ∃ b, q=embed S (act (sense J b) x) := by
  constructor
  · rintro ⟨hq,h⟩
    obtain ⟨y,rfl⟩ := (radial_iff hS q).mp hq
    obtain ⟨b,rfl⟩ := (right_iff hR hS hL hp x y).mp h
    exact ⟨b,rfl⟩
  · rintro ⟨b,rfl⟩
    exact ⟨radius hS.le _,(right_iff hR hS hL hp x _).mpr ⟨b,rfl⟩⟩

/-- All four bar lengths in §2.3, scaled by a common Q. -/
def a : ℝ := 240
def H : ℝ := 252
def c : ℝ := 275
def b : ℝ := H^2/c
def R₀ : ℝ := a*H/c

theorem apos : 0 < a := by norm_num [a]
theorem bpos : 0 < b := by norm_num [b,H,c]
theorem cpos : 0 < c := by norm_num [c]
theorem Rpos : 0 < R₀ := by norm_num [R₀,a,H,c]

def quarter (x : State) (u : Bool) : State := act (sense J u) x
theorem quarter_unique (x : State) {u v : Bool} (h : quarter x u=quarter x v) :
    u = v := step_unique x J (by norm_num [J]) h

def Ray (S L : ℝ) (p q : Plane) : Prop := d O q = S ∧ d p q = L

theorem VA {Q : ℝ} (hQ : 0 < Q) (x : State) (A : Plane) :
    Ray (Q*a) (Q*(373*a/c)) (embed (Q*R₀) x) A ↔ ∃ u, A = embed (Q*a) (quarter x u) :=
  right_radial_iff (mul_pos hQ Rpos) (mul_pos hQ apos)
    (mul_nonneg hQ.le (by norm_num [a,c])) (by unfold R₀ a H c; ring) x A

theorem AC {Q : ℝ} (hQ : 0 < Q) (x : State) (C : Plane) :
    Ray (Q*c) (Q*365) (embed (Q*a) x) C ↔ ∃ u, C = embed (Q*c) (quarter x u) :=
  right_radial_iff (mul_pos hQ apos) (mul_pos hQ cpos)
    (mul_nonneg hQ.le (by norm_num)) (by unfold a c; ring) x C

theorem VB {Q : ℝ} (hQ : 0 < Q) (x : State) (B : Plane) :
    Ray (Q*b) (Q*(348*H/c)) (embed (Q*R₀) x) B ↔ ∃ u, B = embed (Q*b) (quarter x u) :=
  right_radial_iff (mul_pos hQ Rpos) (mul_pos hQ bpos)
    (mul_nonneg hQ.le (by norm_num [H,c])) (by unfold R₀ b a H c; ring) x B

/-- Horizontal and vertical directions. The positive coordinate corresponds to true. -/
def horizontal (u : Bool) : State := quarter J (!u)
def vertical (u : Bool) : State := sense J u

theorem horizontal_val (u : Bool) :
    (horizontal u).val = (if u then 1 else -1,0) := by
  cases u <;> norm_num [horizontal,quarter,act,sense,bar,J]

theorem vertical_val (u : Bool) :
    (vertical u).val = (0,if u then 1 else -1) := by
  cases u <;> norm_num [vertical,sense,bar,J]

theorem quarter_h (v u : Bool) :
    quarter (horizontal v) u = vertical (v == u) := by
  cases v <;> cases u <;> apply Subtype.ext <;>
    norm_num [vertical,horizontal,quarter,act,sense,bar,J]

theorem h_iff {S : ℝ} (p : Plane) :
    (∃ u, p = embed S (quarter J u)) ↔ ∃ v, p = embed S (horizontal v) := by
  constructor
  · rintro ⟨u,rfl⟩
    exact ⟨!u,by simp [horizontal]⟩
  · rintro ⟨v,rfl⟩
    exact ⟨!v,rfl⟩

theorem v_iff {S : ℝ} (v : Bool) (p : Plane) :
    (∃ u, p = embed S (quarter (horizontal v) u)) ↔ ∃ u, p = embed S (vertical u) := by
  constructor
  · rintro ⟨u,rfl⟩
    exact ⟨v == u,by rw [quarter_h]⟩
  · rintro ⟨u,rfl⟩
    exact ⟨v == u,by rw [quarter_h]; cases v <;> cases u <;> rfl⟩

theorem horizontal_unique {u v : Bool} (h : horizontal u = horizontal v) : u=v := by
  have he : (!u) = (!v) := quarter_unique J h
  simpa using congrArg Bool.not he

theorem vertical_unique {u v : Bool} (h : vertical u = vertical v) : u=v := by
  exact step_unique start J (by norm_num [J]) (congrArg (fun z => act z start) h)

/-- The measured planar framework of §2.3. B denotes B' in that section. -/
def Framework (Q : ℝ) (t : ℕ → State) (m : ℕ) (p : ℕ → Plane) (A B C D : Plane) : Prop :=
  Chain (Q*R₀) J t m p ∧
  Ray (Q*a) (Q*(373*a/c)) (p 0) A ∧
  Ray (Q*b) (Q*(348*H/c)) (p 0) B ∧
  Ray (Q*c) (Q*365) A C ∧
  Ray (Q*b) (Q*(348*H/c)) (p m) D

def coded (Q : ℝ) (t : ℕ → State) (m : ℕ) (p : ℕ → Plane) (A B C D : Plane)
    (s : Word) (u v w z : Bool) : Prop :=
  (∀ i ≤ m, p i = embed (Q*R₀) (act J (walk (spins J t) s i))) ∧
  A = embed (Q*a) (horizontal u) ∧
  B = embed (Q*b) (horizontal v) ∧
  C = embed (Q*c) (vertical w) ∧
  D = embed (Q*b) (quarter (act J (walk (spins J t) s m)) z)

theorem framework_iff {Q : ℝ} (hQ : 0 < Q) (t : ℕ → State) (m : ℕ) (p : ℕ → Plane)
    (A B C D : Plane) :
    Framework Q t m p A B C D ↔ ∃ s u v w z, coded Q t m p A B C D s u v w z := by
  constructor
  · rintro ⟨hp,ha,hb,hc,hd⟩
    obtain ⟨s,hs⟩ := (chain_iff (mul_pos hQ Rpos) J t m p).mp hp
    rw [hp.1,VA hQ,h_iff] at ha
    rw [hp.1,VB hQ,h_iff] at hb
    obtain ⟨u,hu⟩ := ha
    obtain ⟨v,hv⟩ := hb
    rw [hu,AC hQ,v_iff] at hc
    rw [hs m le_rfl,VB hQ] at hd
    obtain ⟨w,hw⟩ := hc
    obtain ⟨z,hz⟩ := hd
    exact ⟨s,u,v,w,z,hs,hu,hv,hw,hz⟩
  · rintro ⟨s,u,v,w,z,hs,hu,hv,hw,hz⟩
    have hp := (chain_iff (mul_pos hQ Rpos) J t m p).mpr ⟨s,hs⟩
    refine ⟨hp,?_,?_,?_,?_⟩
    · rw [hp.1,VA hQ,h_iff]; exact ⟨u,hu⟩
    · rw [hp.1,VB hQ,h_iff]; exact ⟨v,hv⟩
    · rw [hu,AC hQ,v_iff]; exact ⟨w,hw⟩
    · rw [hs m le_rfl,VB hQ]; exact ⟨z,hz⟩

theorem framework_unique {Q : ℝ} (hQ : 0 < Q) {t : ℕ → State} {m : ℕ}
    (ht : ∀ i < m, (t i).val.2 ≠ 0) {p : ℕ → Plane} {A B C D : Plane}
    {s s' : Word} {u v w z u' v' w' z' : Bool}
    (h : coded Q t m p A B C D s u v w z) (h' : coded Q t m p A B C D s' u' v' w' z') :
    (∀ i < m, s i = s' i) ∧ u=u' ∧ v=v' ∧ w=w' ∧ z=z' := by
  obtain ⟨hs,hu,hv,hw,hz⟩ := h
  obtain ⟨hs',hu',hv',hw',hz'⟩ := h'
  have hr := mul_pos hQ Rpos
  refine ⟨chain_unique hr J t m ht s s' (fun i hi => (hs i hi).symm.trans (hs' i hi)),
    horizontal_unique (embed_inj (mul_pos hQ apos) (hu.symm.trans hu')),
    horizontal_unique (embed_inj (mul_pos hQ bpos) (hv.symm.trans hv')),
    vertical_unique (embed_inj (mul_pos hQ cpos) (hw.symm.trans hw')),?_⟩
  rw [embed_inj hr ((hs m le_rfl).symm.trans (hs' m le_rfl))] at hz
  exact quarter_unique _ (embed_inj (mul_pos hQ bpos) (hz.symm.trans hz'))

/-- Explicit direct replay, including the independent four auxiliary signs. -/
theorem replay {Q : ℝ} (hQ : 0 < Q) (t : ℕ → State) (m : ℕ) (s : Word)
    (u v w z : Bool) :
    Framework Q t m (fun i => embed (Q*R₀) (act J (walk (spins J t) s i)))
      (embed (Q*a) (horizontal u)) (embed (Q*b) (horizontal v))
      (embed (Q*c) (vertical w)) (embed (Q*b) (quarter (act J (walk (spins J t) s m)) z)) :=
  (framework_iff hQ t m _ _ _ _ _).mpr ⟨s,u,v,w,z,fun _ _ => rfl,rfl,rfl,rfl,rfl⟩

/-- Chord from a half-angle represented by a unit pair. -/
theorem half_chord (x : State) :
    chord (act x x) = 2*|x.val.2| := by
  have h := pair x start
  rw [act_start] at h
  exact h

theorem distinct_radii :
    0 < R₀ ∧ R₀ < 220 ∧ 225 < b ∧ b < a ∧ a < c ∧ 225 * (1-b/c) > 1 := by
  norm_num [R₀,b,H,a,c]

/-- Explicit recursive pole coordinates. Only indices 0 to k of the first
argument and 0 to k-1 of the second argument are used at dimension k.
The pair w is (cos ω, sin ω) for the rotation in the construction. -/
abbrev Vec := ℕ → ℝ
def dot : ℕ → Vec → Vec → ℝ
  | 0, _, _ => 0
  | k+1, x, y => dot k x y + x k * y k

def apex (k : ℕ) : Vec := fun j => if j = k then 1 else 0
def base (w : State) (k : ℕ) (x : Vec) : Vec := fun j =>
  if j = k then w.val.1 else w.val.2 * x j

def simplex (w : State) : ℕ → ℕ → Vec
  | 0, _ => fun _ => 0
  | 1, i => fun _ => if i = 0 then -1 else 1
  | k+2, i => if i = k+2 then apex (k+1) else base w (k+1) (simplex w (k+1) i)

theorem dot_zero {k : ℕ} (x y : Vec) (hz : ∀ i < k, x i=0) :
    dot k x y = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [dot,ih (fun i hi => hz i (by omega)),hz k (by omega),zero_mul,add_zero]

theorem dot_apex {d k : ℕ} (h : d ≤ k) (x : Vec) : dot d x (apex k) = 0 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [dot,ih (by omega),show apex k d = 0 by simp [apex,show d ≠ k by omega]]
    ring

theorem dot_base (w : State) {d k : ℕ} (h : d ≤ k) (x y : Vec) :
    dot d x (base w k y) = w.val.2 * dot d x y := by
  induction d with
  | zero => simp [dot]
  | succ d ih =>
    rw [dot,ih (by omega),dot]
    simp [base,show d ≠ k by omega]
    ring

theorem dot_symm (k : ℕ) (x y : Vec) : dot k x y = dot k y x := by
  induction k with
  | zero => rfl
  | succ k ih => rw [dot,dot,ih,mul_comm (x k)]

theorem simplex_unit (w : State) (k : ℕ) (i : ℕ) :
    dot (k+1) (simplex w (k+1) i) (simplex w (k+1) i) = 1 := by
  induction k with
  | zero =>
    by_cases h : i = 0 <;> simp [simplex,dot,h]
  | succ k ih =>
    rw [simplex]
    split
    · rw [dot,dot_apex le_rfl]
      simp [apex]
    · rw [dot,dot_base w le_rfl,dot_symm _ (base _ _ _),dot_base w le_rfl,ih]
      simp [base]
      linarith only [w.property]

theorem dot_restrict (w : State) (k : ℕ) (x : Vec) {i : ℕ} (hi : i ≤ k+1) :
    dot (k+2) x (simplex w (k+2) i) =
      w.val.2 * dot (k+1) x (simplex w (k+1) i) + x (k+1) * w.val.1 := by
  rw [simplex]
  split
  · omega
  rw [dot,dot_base w le_rfl]
  simp [base]

/-- The explicit poles span their whole affine space, by induction. -/
theorem simplex_spans (w : State) (hw : w.val.2 ≠ 0) (k : ℕ) (x : Vec)
    (h : ∀ i ≤ k+1, dot (k+1) x (simplex w (k+1) i) =
                      dot (k+1) x (simplex w (k+1) 0)) :
    ∀ j < k+1, x j = 0 := by
  induction k with
  | zero =>
    have hh := h 1 le_rfl
    norm_num [dot,simplex] at hh
    intro j hj
    rw [show j=0 by omega]
    linarith
  | succ k ih =>
    have hz : ∀ j < k+1, x j = 0 := by
      apply ih
      intro i hi
      have hh := h i (by omega)
      rw [dot_restrict w k x hi,dot_restrict w k x (Nat.zero_le _)] at hh
      exact mul_left_cancel₀ hw (add_right_cancel hh)
    intro j hj
    by_cases hj' : j < k+1
    · exact hz j hj'
    rw [show j = k+1 by omega]
    have hh := h (k+2) le_rfl
    rw [dot_restrict w k x (Nat.zero_le _),dot_zero x _ hz,simplex] at hh
    simp only [↓reduceIte] at hh
    rw [dot,dot_apex le_rfl] at hh
    have hc : 1 - w.val.1 ≠ 0 := by
      intro h0
      have hw' := w.property
      rw [show w.val.1=1 by linarith] at hw'
      exact hw (by nlinarith only [hw'])
    have ha : apex (k+1) (k+1) = 1 := by simp [apex]
    rw [ha] at hh
    exact (mul_eq_zero.mp (show x (k+1) * (1 - w.val.1)=0 by linarith only [hh])).resolve_right hc

def residual (r : ℝ) (x y : Vec) : Vec := fun i => x i - r*y i

theorem dot_residual (k : ℕ) (r : ℝ) (x y : Vec) :
    dot k (residual r x y) (residual r x y) = dot k x x + r^2 * dot k y y - 2*r*dot k x y := by
  induction k with
  | zero => simp [dot]
  | succ k ih =>
    simp only [dot,ih]
    dsimp [residual]
    ring

theorem dot_pos (k : ℕ) (x : Vec) : 0 ≤ dot k x x := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => rw [dot]; exact add_nonneg ih (mul_self_nonneg _)

/-- Distance in the orthogonal product of the original plane with k axes,
from (p,x) to the pole (0,r y). -/
def poleDist (k : ℕ) (r : ℝ) (p : Plane) (x y : Vec) : ℝ :=
  Real.sqrt ((d O p)^2 + dot k (residual r x y) (residual r x y))

theorem pole_sq (w : State) (k : ℕ) (r : ℝ) (p : Plane) (x : Vec) (i : ℕ) :
    (poleDist (k+1) r p x (simplex w (k+1) i))^2 =
    (d O p)^2 + (dot (k+1) x x + r^2 - 2*r*dot (k+1) x (simplex w (k+1) i)) := by
  unfold poleDist
  rw [Real.sq_sqrt (add_nonneg (sq_nonneg _) (dot_pos _ _)),dot_residual,simplex_unit,mul_one]

/-- Geometric lifting for every positive perpendicular dimension k+1, so that
the total ambient dimension is k+3. This includes the antipodal construction
in space (k=0). The distances themselves, not just their squares, are used. -/
theorem lift_iff (w : State) (hw : w.val.2 ≠ 0) (k : ℕ) {r R L : ℝ} (hr : 0 < r)
    (hR : 0 ≤ R) (hL : 0 ≤ L) (hp : L^2=r^2+R^2) (p : Plane) (x : Vec) :
    (∀ i ≤ k+1, poleDist (k+1) r p x (simplex w (k+1) i) = L) ↔
       d O p = R ∧ ∀ j < k+1, x j = 0 := by
  constructor
  · intro h
    have hh := pole_sq w k r p x 0
    rw [h 0 (Nat.zero_le _)] at hh
    have hz : ∀ j < k+1, x j = 0 := by
      apply simplex_spans w hw k x
      intro i hi
      have h' := pole_sq w k r p x i
      rw [h i hi] at h'
      apply mul_left_cancel₀ hr.ne'
      linarith only [h',hh]
    rw [dot_zero x x hz,dot_zero x _ hz] at hh
    exact ⟨sq_nonneg_eq (pos _ _) hR (by linarith only [hh,hp]),hz⟩
  · rintro ⟨hd,hz⟩ i _
    have hh := pole_sq w k r p x i
    rw [dot_zero x x hz,dot_zero x _ hz,hd] at hh
    exact sq_nonneg_eq (Real.sqrt_nonneg _) hL (by linarith only [hh,hp])

/-- Exact pole lengths after the common scale Q. -/
def lifted (w : State) (k : ℕ) (Q L : ℝ) (p : Plane) (x : Vec) : Prop :=
  ∀ i ≤ k+1, poleDist (k+1) (Q*H) p x (simplex w (k+1) i) = Q*L

theorem Hpos : 0 < H := by norm_num [H]

theorem liftA (w : State) (hw : w.val.2 ≠ 0) (k : ℕ) {Q : ℝ} (hQ : 0 < Q)
    (p : Plane) (x : Vec) :
    lifted w k Q 348 p x ↔ d O p = Q*a ∧ ∀ j < k+1, x j = 0 :=
  lift_iff w hw k (mul_pos hQ Hpos) (mul_pos hQ apos).le
    (mul_nonneg hQ.le (by norm_num )) (by unfold H a; ring) p x

theorem liftB (w : State) (hw : w.val.2 ≠ 0) (k : ℕ) {Q : ℝ} (hQ : 0 < Q)
    (p : Plane) (x : Vec) :
    lifted w k Q (373*H/c) p x ↔ d O p = Q*b ∧ ∀ j < k+1, x j = 0 :=
  lift_iff w hw k (mul_pos hQ Hpos) (mul_pos hQ bpos).le
    (mul_nonneg hQ.le (by norm_num [H,c])) (by unfold b H c; ring) p x

theorem liftC (w : State) (hw : w.val.2 ≠ 0) (k : ℕ) {Q : ℝ} (hQ : 0 < Q)
    (p : Plane) (x : Vec) :
    lifted w k Q 373 p x ↔ d O p = Q*c ∧ ∀ j < k+1, x j = 0 :=
  lift_iff w hw k (mul_pos hQ Hpos) (mul_pos hQ cpos).le
    (mul_nonneg hQ.le (by norm_num )) (by unfold H c; ring) p x

theorem liftV (w : State) (hw : w.val.2 ≠ 0) (k : ℕ) {Q : ℝ} (hQ : 0 < Q)
    (p : Plane) (x : Vec) :
    lifted w k Q (365*H/c) p x ↔ d O p = Q*R₀ ∧ ∀ j < k+1, x j = 0 :=
  lift_iff w hw k (mul_pos hQ Hpos) (mul_pos hQ Rpos).le
    (mul_nonneg hQ.le (by norm_num [H,c])) (by unfold R₀ a H c; ring) p x

abbrev Vertex := Plane × Vec
def flat (k : ℕ) (p : Vertex) : Prop := ∀ j < k+1, p.2 j = 0

def spatialDist (k : ℕ) (p q : Vertex) : ℝ :=
  Real.sqrt (d p.1 q.1 ^2 + dot (k+1) (residual 1 p.2 q.2) (residual 1 p.2 q.2))

theorem flat_dist {k : ℕ} {p q : Vertex} (hp : flat k p) (hq : flat k q) :
    spatialDist k p q = d p.1 q.1 := by
  have hz : ∀ j < k+1, residual 1 p.2 q.2 j = 0 := by
    intro j hj
    simp [residual,hp j hj,hq j hj]
  unfold spatialDist
  rw [dot_zero _ _ hz,add_zero,Real.sqrt_sq (pos _ _)]

/-- A spatial placement with the pole simplex fixed in the stated gauge.
Only lengths from a nonpole to the poles and lengths along tree edges are
specified. No flatness, directions or right angles are assumed. -/
def Spatial (w : State) (k : ℕ) (Q : ℝ) (t : ℕ → State) (m : ℕ)
    (p : ℕ → Vertex) (A B C D : Vertex) : Prop :=
  (p 0).1 = embed (Q*R₀) J ∧
  (∀ i ≤ m, lifted w k Q (365*H/c) (p i).1 (p i).2) ∧
  lifted w k Q 348 A.1 A.2 ∧
  lifted w k Q (373*H/c) B.1 B.2 ∧
  lifted w k Q 373 C.1 C.2 ∧
  lifted w k Q (373*H/c) D.1 D.2 ∧
  (∀ i < m, spatialDist k (p i) (p (i+1)) = Q*R₀*chord (t i)) ∧
  spatialDist k (p 0) A = Q*(373*a/c) ∧
  spatialDist k (p 0) B = Q*(348*H/c) ∧
  spatialDist k A C = Q*365 ∧
  spatialDist k (p m) D = Q*(348*H/c)

def AllFlat (k m : ℕ) (p : ℕ → Vertex) (A B C D : Vertex) : Prop :=
  (∀ i ≤ m, flat k (p i)) ∧ flat k A ∧ flat k B ∧ flat k C ∧ flat k D

theorem spatial_iff (w : State) (hw : w.val.2 ≠ 0) (k : ℕ) {Q : ℝ} (hQ : 0 < Q)
    (t : ℕ → State) (m : ℕ) (p : ℕ → Vertex) (A B C D : Vertex) :
    Spatial w k Q t m p A B C D ↔
      AllFlat k m p A B C D ∧ Framework Q t m (fun i => (p i).1) A.1 B.1 C.1 D.1 := by
  unfold Spatial
  rw [liftA w hw k hQ,liftB w hw k hQ,liftC w hw k hQ,liftB w hw k hQ]
  constructor
  · rintro ⟨h0,hp,⟨ra,fa⟩,⟨rb,fb⟩,⟨rc,fc⟩,⟨rd,fd⟩,he,ha,hb,hc,hd⟩
    have hr : ∀ i ≤ m, d O (p i).1 = Q*R₀ ∧ flat k (p i) :=
      fun i hi => (liftV w hw k hQ _ _).mp (hp i hi)
    have fp := fun i hi => (hr i hi).2
    rw [flat_dist (fp 0 (Nat.zero_le _)) fa] at ha
    rw [flat_dist (fp 0 (Nat.zero_le _)) fb] at hb
    rw [flat_dist (p := A) (q := C) (k := k) fa fc] at hc
    rw [flat_dist (fp m le_rfl) fd] at hd
    refine ⟨⟨fp,fa,fb,fc,fd⟩,⟨h0,fun i hi => (hr i hi).1,?_⟩,
      ⟨ra,ha⟩,⟨rb,hb⟩,⟨rc,hc⟩,⟨rd,hd⟩⟩
    intro i hi
    have hh := he i hi
    rw [flat_dist (fp i hi.le) (fp (i+1) hi)] at hh
    exact hh
  · rintro ⟨⟨fp,fa,fb,fc,fd⟩,⟨h0,hr,he⟩,⟨ra,ha⟩,⟨rb,hb⟩,⟨rc,hc⟩,⟨rd,hd⟩⟩
    refine ⟨h0,fun i hi => (liftV w hw k hQ _ _).mpr ⟨hr i hi,fp i hi⟩,
      ⟨ra,fa⟩,⟨rb,fb⟩,⟨rc,fc⟩,⟨rd,fd⟩,?_,?_,?_,?_,?_⟩
    · intro i hi
      rw [flat_dist (fp i hi.le) (fp (i+1) hi)]
      exact he i hi
    · rw [flat_dist (fp 0 (Nat.zero_le _)) fa]; exact ha
    · rw [flat_dist (fp 0 (Nat.zero_le _)) fb]; exact hb
    · rw [flat_dist fa fc]; exact hc
    · rw [flat_dist (fp m le_rfl) fd]; exact hd

theorem spatial_code_iff (ω : State) (hω : ω.val.2 ≠ 0) (k : ℕ) {Q : ℝ} (hQ : 0 < Q)
    (t : ℕ → State) (m : ℕ) (p : ℕ → Vertex) (A B C D : Vertex) :
    Spatial ω k Q t m p A B C D ↔ AllFlat k m p A B C D ∧
      ∃ s u v w z, coded Q t m (fun i => (p i).1) A.1 B.1 C.1 D.1 s u v w z := by
  rw [spatial_iff ω hω k hQ,framework_iff hQ]

#print axioms chain_iff
#print axioms chain_unique
#print axioms half_chord
#print axioms framework_iff
#print axioms framework_unique
#print axioms replay
#print axioms distinct_radii
#print axioms simplex_spans
#print axioms lift_iff
#print axioms spatial_code_iff
end
end SignedWalk.Circle.Bars
