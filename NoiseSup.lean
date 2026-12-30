import AngleScale
import AdverseNoise
import IntegerBars
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
Worst-order relative noise. k is the transverse dimension. A frame sends
the physical Euclidean coordinates into a common observation gauge.
All four extra labels and all k+1 poles are reported. The levels are
specified by the equivalent normalized winner predicate. Only chain labels
can collide there. The upper bound uses just translated copies.
-/
namespace SignedWalk.Circle.Radix.NoiseSup
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
open AdverseNoise Codes.Graph
variable {X : Type} {G : Gauge X} {Q e : ℝ} {k : ℕ}

structure View (G : Gauge X) (k : ℕ) where
  plane : (Fin k → ℝ) → AngleScale.Placement G
  metric : ∀ u v x y, G.d ((plane u).f x) ((plane v).f y) ^ 2 =
    d x y ^ 2 + ∑ j : Fin k, (u j - v j)^2

def moved (F : View G k) (v : Plane) : View G k where
  plane u := AngleScale.translated (F.plane u) v
  metric := by
    intro u w x y
    dsimp only [AngleScale.translated]
    rw [F.metric]
    simp [d,shift]

def height (Q : ℝ) (i : Fin (k+1)) (j : Fin k) :=
  Q*Bars.H*Bars.simplex pole k i.val j.val
def place (F : View G k) (Q : ℝ) (x : Plane) := (F.plane 0).f (Bars.scale Q x)

def Recover (G : Gauge X) (k : ℕ) (I : Input) (Q e : ℝ) : Prop :=
  ∃ read : (ℕ → X) → X → X → X → X → (Fin (k+1) → X) → ℕ → ℕ → Bool,
  ∀ (F : View G k) p a b c r, winner I p a b c r →
    ∀ W A B C D P,
      (∀ i ≤ I.m, G.d (place F Q (p i)) (W i) ≤ (Q*Bars.R₀)*e) →
      G.d (place F Q a) A ≤ (Q*Bars.R₀)*e →
      G.d (place F Q b) B ≤ (Q*Bars.R₀)*e →
      G.d (place F Q c) C ≤ (Q*Bars.R₀)*e →
      G.d (place F Q r) D ≤ (Q*Bars.R₀)*e →
      (∀ i, G.d ((F.plane (height Q i)).f Bars.O) (P i) ≤ (Q*Bars.R₀)*e) →
      ∀ i j, i ≤ I.m → j ≤ I.m → (read W A B C D P i j = true ↔ p i = p j)

def frame (I : Input) (F : View G k) (hQ : 0 < Q) :
    Frame I.model (AngleScale.unitGauge G (mul_pos hQ Bars.Rpos)) where
  f x := place F Q (Bars.embed Bars.R₀ (act J x))
  inj := by
    intro x y he
    have eq := (F.plane 0).inj he
    have h : act J x = act J y := by
      apply Bars.embed_inj (mul_pos hQ Bars.Rpos)
      simpa only [Bars.embed,Bars.scale,mul_assoc] using eq
    have z := congrArg (act (bar J)) h
    rwa [inverse,inverse] at z
  iso := by
    intro x y
    change G.d _ _ / (Q*Bars.R₀) = ds x y
    rw [place,place,(F.plane 0).iso,Bars.d_scale hQ.le,Bars.d_embed Bars.Rpos.le,iso,
      ←mul_assoc,mul_div_cancel_left₀ _ (mul_pos hQ Bars.Rpos).ne']

theorem lower (G : Gauge X) (k : ℕ) (I : Input) (hQ : 0 < Q)
    (safe : e ≤ 1/2-3227*I.s/200) : Recover G k I Q e := by
  refine ⟨fun W _ _ _ _ _ ↦ detect I.model (AngleScale.unitGauge G (mul_pos hQ Bars.Rpos)) W,?_⟩
  intro F p a b c r win W A B C D P obs _ _ _ _ _ i j hi hj
  obtain ⟨x,u,v,w,z,hp,_⟩ := (Bars.framework_iff one_pos _ _ _ _ _ _ _).mp win.1
  simp only [one_mul] at hp
  have hn : Noise (frame I F hQ) x W I.m e := by
    intro l hl
    have t := obs l hl
    rw [hp l hl] at t
    exact (div_le_iff₀' (mul_pos hQ Bars.Rpos)).mpr t
  refine (I.observed hn safe hi hj).trans ?_
  rw [hp i hi,hp j hj]
  constructor
  · intro h
    exact congrArg (fun y ↦ Bars.embed Bars.R₀ (act J y)) ((frame I F hQ).inj _ _ h)
  · exact congrArg (place F Q)

lemma translated_dist (F : View G k) (v x y : Plane) (Q : ℝ) :
    G.d (place (moved F (Bars.scale Q v)) Q x) ((F.plane 0).f y) =
      d (Bars.scale Q (shift v x)) y := by
  dsimp only [place,moved,AngleScale.translated]
  rw [AngleScale.translated_scale,(F.plane 0).iso]

theorem reduce (F : View G k) (I : Input) (odd : ∃ t, I.m=2*t+1)
    (ok : Recover G k I Q e) : ScaledIdentifies I Q e := by
  classical
  obtain ⟨read,hr⟩ := ok
  let f (W : ℕ → Plane) (T : Extra → Plane) :=
    read ((F.plane 0).f ∘ W) ((F.plane 0).f (T .a)) ((F.plane 0).f (T .b))
      ((F.plane 0).f (T .c)) ((F.plane 0).f (T .d))
      (fun i ↦ (F.plane (height Q i)).f (T .centre))
  refine ⟨fun W T ↦ decide (∃ i j, i < j ∧ j ≤ I.m ∧ f W T i j = true),?_⟩
  intro p a b c r hw v W T hn ht
  have hp (i : Fin (k+1)) :
      G.d (((moved F (Bars.scale Q v)).plane (height Q i)).f Bars.O)
        ((F.plane (height Q i)).f (T .centre)) ≤ Q*Bars.R₀*e := by
    dsimp only [moved,AngleScale.translated]
    rw [(F.plane _).iso]
    simpa [anchors,shift,Bars.O,Bars.scale] using ht .centre
  have dec : ∀ i j, i ≤ I.m → j ≤ I.m → (f W T i j = true ↔ p i = p j) := by
    apply hr (moved F (Bars.scale Q v)) p a b c r hw
    · intro i hi
      rw [Function.comp_apply,translated_dist]
      exact hn i hi
    · rw [translated_dist]; exact ht .a
    · rw [translated_dist]; exact ht .b
    · rw [translated_dist]; exact ht .c
    · rw [translated_dist]; exact ht .d
    · exact hp
  have ne : r.2 ≠ 0 := by
    obtain ⟨_,_,_,_,_,_,ho,_⟩ := (I.bar_to_area _ _ _ _ _ odd).mp hw
    intro he
    have hh : c.2*r.2 < 0 := ho.2
    rw [he,mul_zero] at hh
    exact (lt_irrefl _ hh)
  rw [decide_eq_true_eq]
  constructor
  · rintro ⟨i,j,hij,hj,h⟩
    exact .inl ⟨i,j,hij,hj,(dec i j (by omega) hj).mp h⟩
  · rintro (⟨i,j,hij,hj,h⟩|⟨i,hi,h⟩)
    · exact ⟨i,j,hij,hj,(dec i j (by omega) hj).mpr h⟩
    · exact False.elim (h (Bars.no_auxiliary_collisions one_pos hw.1 ne i hi))

#print axioms lower
#print axioms reduce

variable {U : Type} [Fintype U] {n : ℕ} (H : Inc U n)

abbrev steps (U : Type) [Fintype U] (n : ℕ) := 2*Fintype.card (Box U n)+1
def invB (m : ℕ) : ℝ := 1/(1000000*((m:ℝ)+1))
def lo (m : ℕ) : ℝ := 1/2 - 3227 * invB m / 200
def hi (m : ℕ) : ℝ := 1/2 + 3227 * invB m / 100
def Common (q : ℚ) := ∀ (o : ℕ → Col U n) (ho : Codes.Ordered (steps U n) o),
  (setup H ho).Admissible q
def feasible (G : Gauge X) (k : ℕ) (Q : ℝ) {q : ℚ} (ha : Common H q) : Set ℝ :=
  {e | 0 ≤ e ∧ ∀ (o : ℕ → Col U n) (ho : Codes.Ordered (steps U n) o),
    Recover G k ((setup H ho).book q (ha o ho)) Q e}

theorem supremum (F : View G k) (a b : E n) (hne : a ≠ b) {q : ℚ}
    (ha : Common H q) (hQ : 0 < Q) :
    let m := steps U n
    let T := feasible H G k Q ha
    lo m ∈ T ∧ (∀ x ∈ T, x < hi m) ∧ lo m ≤ sSup T ∧ sSup T ≤ hi m := by
  let m := steps U n
  let T := feasible H G k Q ha
  obtain ⟨o,ho,_,bad⟩ := all_scales H a b hne
  have good : lo m ∈ T := by
    constructor
    · change 0 ≤ 1/2 - 3227 * (setup H ho).s / 200
      linarith [(setup H ho).ssmall]
    · intro p hp
      exact lower G k _ hQ le_rfl
  have bound : ∀ x ∈ T, x < hi m := by
    intro x hx
    apply lt_of_not_ge
    intro xh
    apply (bad q (ha o ho) x xh Q hQ).1
    exact reduce F _ ⟨Fintype.card (Box U n),rfl⟩ (hx.2 o ho)
  have ub : hi m ∈ upperBounds T := fun _ h ↦ (bound _ h).le
  exact ⟨good,bound,le_csSup ⟨_,ub⟩ good,csSup_le ⟨_,good⟩ ub⟩

#print axioms supremum

/-- The order-independent integers and offset are constructed once. -/
theorem integer_instance (F : View G k) (a b : E n) (hne : a ≠ b) :
    let m := steps U n
    ∃ (q : ℚ) (ha : Common H q) (Q : ℕ) (T : ℤ),
      0 < Q ∧ 0 < T ∧
      (∀ (o : ℕ → Col U n) (ho : Codes.Ordered m o),
        let I := (setup H ho).book q (ha o ho)
        IntegerBars.Rescaled I k Q ∧ (Q:ℝ)^(k+2)*IntegerBars.threshold I k = T) ∧
      let S := feasible H G k Q ha
      lo m ∈ S ∧ (∀ x ∈ S, x < hi m) ∧ lo m ≤ sSup S ∧ sSup S ≤ hi m := by
  obtain ⟨o,ho,_⟩ := adverse H a b hne
  obtain ⟨q,hq,Q,T,hQ,hT,all⟩ := IntegerBars.common_scale (setup H ho) k
  have ha : Common H q := fun p hp ↦ IntegerBars.reorder_admissible (setup H ho) p hp hq
  exact ⟨q,ha,Q,T,hQ,hT,all,supremum H F a b hne ha (Nat.cast_pos.mpr hQ)⟩

def planar : View ambient 0 where
  plane _ := AngleScale.identity
  metric := by intro u v x y; simp [AngleScale.identity,ambient]

#print axioms integer_instance
#print axioms planar

/-- Concrete Euclidean observation space of ambient dimension k+2. -/
abbrev Euclid (k : ℕ) := EuclideanSpace ℝ (Fin (k+2))
def metric (k : ℕ) : Gauge (Euclid k) := ⟨dist,dist_self,dist_comm,dist_triangle⟩
def append (u : Fin k → ℝ) (x : Plane) : Euclid k :=
  WithLp.toLp 2 (Fin.cons x.1 (Fin.cons x.2 u))

lemma dist_append (u v : Fin k → ℝ) (x y : Plane) :
    dist (append u x) (append v y) ^ 2 = d x y ^ 2 + ∑ j : Fin k, (u j - v j)^2 := by
  rw [EuclideanSpace.dist_sq_eq,Fin.sum_univ_succ,Fin.sum_univ_succ,square]
  simp only [append,PiLp.toLp_apply,Fin.cons_zero,Fin.cons_succ,Real.dist_eq,sq_abs,add_assoc]

def standard (k : ℕ) : View (metric k) k where
  plane u := {
    f := append u
    inj := by
      intro x y he
      have hh := dist_append u u x y
      rw [he,dist_self,square] at hh
      simp only [sub_self,zero_pow (by decide : 2 ≠ 0),Finset.sum_const_zero,add_zero] at hh
      exact Prod.ext (by nlinarith [sq_nonneg (x.2-y.2)]) (by nlinarith [sq_nonneg (x.1-y.1)])
    iso := by
      intro x y
      have hh := dist_append u u x y
      simp only [sub_self,zero_pow (by decide : 2 ≠ 0),Finset.sum_const_zero,add_zero] at hh
      change dist (append u x) (append u y) = d x y
      nlinarith only [hh,pos x y,dist_nonneg (x:=append u x) (y:=append u y)] }
  metric := dist_append

#print axioms standard

end
end SignedWalk.Circle.Radix.NoiseSup

