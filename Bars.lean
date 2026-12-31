module

/-
Geometric realization of signed walks at arbitrary scale.
-/
public import Circle

@[expose] public section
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

end
end SignedWalk.Circle.Bars
