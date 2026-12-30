/-
An adverse pair of winning inputs, including the labelled anchors.
Daniel Kanaan, 2026. Formalization prepared with OpenAI ChatGPT and Codex.
All errors e are relative to the physical chain radius. Translations suffice.
-/
import Value
import CodesBridge
import Perturbed

namespace SignedWalk.Circle.Radix.AdverseNoise
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2700000
open Finset
open Codes.Graph

/-- Multiply by the chain radius and rotate through a positive quarter turn. -/
def back (p : Plane) : Plane := (-Bars.R₀*p.2,Bars.R₀*p.1)
def unitPos (p : Plane) : Plane := (p.2/Bars.R₀,-p.1/Bars.R₀)
theorem back_unit (p : Plane) : back (unitPos p) = p := by
  apply Prod.ext <;> simp [back,unitPos,Bars.R₀,Bars.a,Bars.c,Bars.H] <;> ring
theorem back_shift (v p : Plane) : back (shift v p) = shift (back v) (back p) := by
  apply Prod.ext <;> simp [back,shift] <;> ring
theorem back_distance (p q : Plane) : d (back p) (back q) = Bars.R₀*d p q := by
  apply deq _ _ _ (mul_nonneg Bars.Rpos.le (pos p q))
  rw [mul_pow,square]
  dsimp [back]
  ring

def A := Bars.embed Bars.a (Bars.horizontal true)
def B := Bars.embed Bars.b (Bars.horizontal false)
def C := Bars.embed Bars.c (Bars.vertical true)
def Drot (z : State) := Bars.embed Bars.b (act (bar J) z)
def stop (I : Input) (x : Word) := I.err (range I.m) x
def D (I : Input) (x : Word) := Drot (stop I x)
def chain (I : Input) (x : Word) (i : ℕ) :=
  Bars.embed Bars.R₀ (act J (walk I.model x i))
def unitSign (I : Input) (x : Word) := sigma (range I.m) x = 1

theorem chain_back (I : Input) (x : Word) (i : ℕ) :
    back (walk I.model x i).val = chain I x i := by
  simp [chain,back,Bars.embed,Bars.scale,act,J]

lemma coded (I : Input) (x : Word) (h : unitSign I x) :
    Bars.coded 1 I.rotations I.m (chain I x) A B C (D I x) x true false true true := by
  have he : ideal I.model x I.m = J := by
    change ideal (spins J I.rotations) x I.m = J
    rw [ideal_power,show sigma (range I.m) x = 1 from h,zpow_one]
  simp only [Bars.coded,one_mul]
  refine ⟨fun _ _ => rfl,rfl,rfl,rfl,?_⟩
  change D I x = Bars.embed Bars.b (Bars.quarter (act J (walk I.model x I.m)) true)
  rw [I.path,he]
  change Drot (stop I x) = Bars.embed Bars.b (Bars.quarter (act J (act J (stop I x))) true)
  simp [Drot,Bars.quarter,sense,J,act,bar,Bars.embed,Bars.scale]

lemma D_neg (I : Input) (x : Word) : (D I x).2 < 0 := by
  have z : 999 / 1000 < (stop I x).val.1 :=
    (Input.components (I.small_error x (Finset.Subset.refl _))).2.1
  have e := mul_pos Bars.bpos (show 0 < (stop I x).val.1 by linarith)
  simp only [D,Drot,Bars.embed,Bars.scale,act,bar,J,zero_mul,neg_mul,one_mul]
  linarith

lemma favourable (I : Input) (x : Word) : Input.ok A B C (D I x) := by
  constructor
  · norm_num [A,B,Bars.embed,Bars.scale,Bars.horizontal_val,Bars.a,Bars.b,Bars.c,Bars.H]
  · have hc : 0 < C.2 := by norm_num [C,Bars.embed,Bars.scale,Bars.vertical_val,Bars.c]
    exact mul_neg_of_pos_of_neg hc (D_neg I x)

/-- Distance of the moving point from the same vertical anchor in the physical
    frame and in radius-one coordinates. -/
theorem D_distance (I : Input) (x : Word) :
    d (D I x) (Drot start) = Bars.b * δ (stop I x) := by
  rw [D,Drot,Drot,Bars.d_embed Bars.bpos.le,iso]
  rfl

theorem D_close (I : Input) (x : Word) (g : I.good x) (ne : I.tests ≠ []) :
    d (unitPos (D I x)) (unitPos (Drot start)) ≤ (252/240)*I.s/4 := by
  apply le_of_mul_le_mul_left _ Bars.Rpos
  rw [← back_distance,back_unit,back_unit,D_distance]
  have h := mul_le_mul_of_nonneg_left (I.last_small x g ne) Bars.bpos.le
  exact h.trans (by unfold Bars.b Bars.R₀ Bars.H Bars.c Bars.a; exact le_of_eq (by ring))

inductive Extra where | centre | a | b | c | d
def anchors (a b c d : Plane) : Extra → Plane
| .centre => Bars.O
| .a => a
| .b => b
| .c => c
| .d => d

def labels (p : Plane) := fun j => unitPos (anchors A B C p j)
lemma close (I : Input) (x : Word) (g : I.good x) (ne : I.tests ≠ []) (j : Extra) :
    d (labels (D I x) j) (labels (Drot start) j) ≤ (252/240)*I.s/4 := by
  have self (p : Plane) : d p p ≤ (252/240)*I.s/4 := by
    have hz : d p p = 0 := ambient.self p
    rw [hz];linarith [I.hs]
  cases j with
  | d => exact D_close I x g ne
  | _ => exact self _

def winner (I : Input) (p : ℕ → Plane) (a b c d : Plane) :=
  Bars.Framework 1 I.rotations I.m p a b c d ∧ Hull.T2 I.γ < Input.area p I.m a b c d

theorem winning (I : Input) (x : Word) (g : I.good x) (h : unitSign I x)
    (odd : ∃ k, I.m = 2*k+1) : winner I (chain I x) A B C (D I x) := by
  rw [winner,I.bar_to_area _ _ _ _ _ odd]
  exact ⟨x,true,false,true,true,coded I x h,favourable I x,g⟩

/-- A collision at any two distinct labels, including the four auxiliaries
    and centre. A collision among the latter alone is visible already at i=0. -/
def collision (m : ℕ) (p : ℕ → Plane) (a b c d : Plane) :=
  (∃ i j, i < j ∧ j ≤ m ∧ p i = p j) ∨ ∃ i ≤ m, ¬ [p i,Bars.O,a,b,c,d].Nodup

theorem collision_iff (I : Input) (x : Word) (h : unitSign I x) :
    collision I.m (chain I x) A B C (D I x) ↔
      ∃ i j, i < j ∧ j ≤ I.m ∧ walk I.model x i = walk I.model x j := by
  have fr := (Bars.framework_iff (by norm_num : (0:ℝ) < 1)
    I.rotations I.m (chain I x) A B C (D I x)).2 ⟨_,_,_,_,_,coded I x h⟩
  constructor
  · rintro (⟨i,j,hij,hj,he⟩|⟨i,hi,hne⟩)
    · have h1 := Bars.embed_inj Bars.Rpos he
      have h2 := congrArg (act (bar J)) h1
      rw [inverse,inverse] at h2
      exact ⟨i,j,hij,hj,h2⟩
    · exact False.elim (hne (Bars.no_auxiliary_collisions (by norm_num) fr (D_neg I x).ne i hi))
  · rintro ⟨i,j,hij,hj,he⟩
    exact .inl ⟨i,j,hij,hj,by rw [chain,chain,he]⟩


/-- Unknown translations act on all labels at once. The noise balls are closed.
    The units of e are the chain radius. No anchor, including the centre, is hidden. -/
def Observed (m : ℕ) (p : ℕ → Plane) (a b c d0 v : Plane) (e : ℝ)
    (W : ℕ → Plane) (T : Extra → Plane) :=
  (∀ i ≤ m, d (shift v (p i)) (W i) ≤ Bars.R₀*e) ∧
  ∀ j, d (shift v (anchors a b c d0 j)) (T j) ≤ Bars.R₀*e

def Identifies (I : Input) (e : ℝ) :=
  ∃ read : (ℕ → Plane) → (Extra → Plane) → Bool, ∀ p a b c d0, winner I p a b c d0 →
    ∀ v W T, Observed I.m p a b c d0 v e W T →
      (read W T = true ↔ collision I.m p a b c d0)

lemma transfer (I : Input) (x : Word) (v : Plane) (e : ℝ) (W : ℕ → Plane) (T : Extra → Plane)
    (hn : Noise (view J I.rotations v) x W I.m e)
    (ht : ∀ j, d (shift v (labels (D I x) j)) (T j) ≤ e) :
    Observed I.m (chain I x) A B C (D I x) (back v) e (back ∘ W) (back ∘ T) := by
  constructor
  · intro i hi
    have h : d (shift v (walk I.model x i).val) (W i) ≤ e := hn i hi
    simp only [Function.comp_apply,← chain_back,← back_shift,back_distance]
    exact mul_le_mul_of_nonneg_left h Bars.Rpos.le
  · intro j
    have hj := mul_le_mul_of_nonneg_left (ht j) Bars.Rpos.le
    rw [← back_distance,back_shift,labels,back_unit] at hj
    exact hj

theorem pair_upper (I : Input) (x y : Word) {k : ℕ} (hm : I.m = 2*k+1)
    (ne : I.tests ≠ []) (hx : unitSign I x) (hy : unitSign I y)
    (gx : I.good x) (gy : I.good y) (px : Paired x k) (py : Paired y k)
    (first : ∀ j, j ≤ k → x (2*j) = true)
    (cx : collision I.m (chain I x) A B C (D I x))
    (cy : ¬collision I.m (chain I y) A B C (D I y)) (e : ℝ)
    (large : 1/2+3227*I.s/100 ≤ e) : ¬ Identifies I e := by
  rintro ⟨read,hr⟩
  have sm : cost (spins J I.rotations) (2*k+1) ≤ 3227 * I.s / 100 := by
    rw [← hm]; exact I.cost_lt.le
  apply coordinate_upper I.hs.le px py first sm large
    (labels (D I x)) (labels (D I y)) (labels (Drot start))
    (close I x gx ne) (close I y gy ne)
  refine ⟨fun W T => read (back ∘ W) (back ∘ T),?_,?_⟩
  · intro W T hn ht
    rw [← hm] at hn
    have ht' : ∀ j, d (shift (0,0) (labels (D I x) j)) (T j) ≤ e := by
      intro j
      simpa [shift] using ht j
    exact (hr _ _ _ _ _ (winning I x gx hx ⟨k,hm⟩) _ _ _ (transfer I x _ e W T hn ht')).mpr cx
  · intro W T hn ht
    rw [← hm] at hn
    exact Bool.eq_false_iff.mpr (fun bad => cy
      ((hr _ _ _ _ _ (winning I y gy hy ⟨k,hm⟩) _ _ _ (transfer I y _ e W T hn ht)).mp bad))

variable {U : Type} [Fintype U] {n m : ℕ} {o : ℕ → Col U n} {G : Inc U n}

lemma fits (h : Codes.Ordered m o) (a : E n) :
    (setup G h).agrees (stream o (word G a false)) (word G a false) :=
  fun i _ => stream_ok o (checked G a false).1.1 i

lemma accepted (h : Codes.Ordered m o) {q : ℝ} (ha : (setup G h).Admissible q) (a : E n) :
    let I := (setup G h).book q ha
    I.good (stream o (word G a false)) ∧ unitSign I (stream o (word G a false)) := by
  exact ⟨((setup G h).checks ha (fits h a)).mpr (checked G a false).2,
    ((setup G h).sigma_ref (fits h a) (checked G a false).2).trans (checked G a false).1.2⟩

lemma answer (h : Codes.Ordered m o) {q : ℝ} (ha : (setup G h).Admissible q) (a : E n) :
    let I := (setup G h).book q ha
    let x := stream o (word G a false)
    collision I.m (chain I x) A B C (D I x) ↔ Hit G o m a false := by
  exact (collision_iff _ _ (accepted h ha a).2).trans
    (actual_hit h ha a false _ (.inl (fits h a)))

/-- The order does not depend on q or the error tolerance. For every admissible q
    a decoder must work on winning frameworks subject to the same fixed bars.
    The witness pair has provably opposite answers, including the auxiliaries. -/
theorem upper (G : Inc U n) (a b : E n) (hne : a ≠ b) :
    let k := Fintype.card (Box U n)
    ∃ (o : ℕ → Col U n) (h : Codes.Ordered (2*k+1) o),
      (∃ q : ℚ, (setup G h).Admissible q) ∧
      ∀ (q : ℝ) (ha : (setup G h).Admissible q) (e : ℝ),
        1/2 + 3227*(setup G h).s/100 ≤ e → ¬Identifies ((setup G h).book q ha) e := by
  obtain ⟨o,h,hy,hn,px,py,first,_⟩ := adverse G a b hne
  refine ⟨o,h,(setup G h).choose,fun q ha e he => ?_⟩
  let I := (setup G h).book q ha
  have ne : I.tests ≠ [] := by
    have hr := (setup G h).allc .lock
    have hm : Codes.col (formula G) o .lock ∈ I.tests :=
      List.mem_map.mpr ⟨.lock,hr,rfl⟩
    intro hh;rw [hh] at hm;contradiction
  have ac := accepted h ha a
  have bc := accepted h ha b
  exact pair_upper I _ _ rfl ne ac.2 bc.2 ac.1 bc.1 px py first
    ((answer h ha a).mpr hy) (fun v => hn ((answer h ha b).mp v)) e he

#print axioms pair_upper
#print axioms answer
#print axioms upper


/- Transfer the impossibility to the full spatial gauge. For k+1 perpendicular
coordinates there are k+2 poles and the ambient dimension is k+3. -/
def up (p : Plane) : Bars.Vertex := (p, fun _ => 0)
def trim (k : ℕ) (p : Bars.Vertex) : Bars.Vertex :=
  (p.1,fun j => if j < k+1 then p.2 j else 0)
def liftShift (v : Plane) (p : Bars.Vertex) : Bars.Vertex := (shift v p.1,p.2)
def fixedPole (k i : ℕ) : Bars.Vertex :=
  trim k (Bars.O, Hull.scaledPoles pole (k+1) Bars.H i)

lemma trim_up (k : ℕ) (p : Plane) : trim k (up p) = up p := by simp [trim,up]
lemma up_inj {p q : Plane} : up p = up q ↔ p = q :=
  ⟨fun h => congrArg Prod.fst h, fun h => congrArg up h⟩
lemma same_normal (k : ℕ) (p q : Plane) (z : Bars.Vec) :
    Bars.spatialDist k (p,z) (q,z) = d p q := by
  have hz : ∀ j < k+1, Bars.residual 1 z z j = 0 := by simp [Bars.residual]
  change Real.sqrt (d p q ^ 2 + Bars.dot (k+1) (Bars.residual 1 z z) (Bars.residual 1 z z)) = _
  rw [Bars.dot_zero _ _ hz,add_zero,Real.sqrt_sq (pos p q)]

lemma pole_off (k i : ℕ) (p : Plane) : fixedPole k i ≠ up p := by
  intro h
  have hz (t : ℕ) (ht : t < k+1) : Bars.simplex pole (k+1) i t = 0 := by
    have hh := congrFun (congrArg Prod.snd h) t
    simp only [fixedPole,trim,Hull.scaledPoles,up,ite_eq_left ht] at hh
    exact (mul_eq_zero.mp hh).resolve_left Bars.Hpos.ne'
  have hu := Bars.simplex_unit pole k i
  rw [Bars.dot_zero _ _ hz] at hu
  norm_num at hu

lemma simplex_inj (k i j : ℕ) (hi : i ≤ k+1) (hj : j ≤ k+1)
    (he : ∀ t < k+1, Bars.simplex pole (k+1) i t = Bars.simplex pole (k+1) j t) : i = j := by
  induction k generalizing i j with
  | zero =>
    have h := he 0 (by omega)
    simp only [Bars.simplex] at h
    split_ifs at h <;> first | omega | norm_num at h
  | succ k ih =>
    have h := he (k+1) (by omega)
    by_cases ii : i = k+2
    · by_cases jj : j = k+2
      · omega
      · norm_num [Bars.simplex,ii,jj,Bars.apex,Bars.base,pole_x] at h
    · by_cases jj : j = k+2
      · norm_num [Bars.simplex,ii,jj,Bars.apex,Bars.base,pole_x] at h
      · apply ih i j (by omega) (by omega)
        intro t ht
        have h' := he t (by omega)
        simp only [Bars.simplex,ite_eq_right ii,ite_eq_right jj,Bars.base,ite_eq_right ht.ne] at h'
        exact mul_left_cancel₀ pole_pos.ne' h'

lemma poles_inj (k i j : ℕ) (hi : i ≤ k+1) (hj : j ≤ k+1)
    (he : fixedPole k i = fixedPole k j) : i = j := by
  apply simplex_inj k i j hi hj
  intro t ht
  have h := congrFun (congrArg Prod.snd he) t
  simp only [fixedPole,trim,Hull.scaledPoles,ite_eq_left ht] at h
  exact mul_left_cancel₀ Bars.Hpos.ne' h

def groups (k : ℕ) (p a b c d0 : Bars.Vertex) :=
  [trim k p,trim k a,trim k b,trim k c,trim k d0]

def spCollision (k m : ℕ) (p : ℕ → Bars.Vertex) (a b c d0 : Bars.Vertex) :=
  (∃ i j, i < j ∧ j ≤ m ∧ trim k (p i) = trim k (p j)) ∨
  (∃ i ≤ m, ¬(groups k (p i) a b c d0).Nodup) ∨
  (∃ i ≤ m, ∃ j ≤ k+1, fixedPole k j ∈ groups k (p i) a b c d0) ∨
  (∃ i ≤ k+1, ∃ j ≤ k+1, i < j ∧ fixedPole k i = fixedPole k j)

lemma up_collision (I : Input) (k : ℕ) (p : ℕ → Plane) (a b c d0 : Plane)
    (good : winner I p a b c d0) (odd : ∃ t, I.m = 2*t+1) :
    spCollision k I.m (up ∘ p) (up a) (up b) (up c) (up d0) ↔ collision I.m p a b c d0 := by
  have hc := good.1
  obtain ⟨x,u,v,w,z,_,ho,_⟩ := (I.bar_to_area p a b c d0 odd).mp good
  have hn : d0.2 ≠ 0 := by
    intro hz
    have hj : c.2 * d0.2 < 0 := ho.2
    rw [hz,mul_zero] at hj; exact (lt_irrefl _ hj)
  have no (i : ℕ) (hi : i ≤ I.m) := Bars.no_auxiliary_collisions (by norm_num) hc hn i hi
  constructor
  · rintro (⟨i,j,hij,hj,he⟩|⟨i,hi,hh⟩|⟨i,_,j,_,hh⟩|⟨i,hi,j,hj,hij,he⟩)
    · exact .inl ⟨i,j,hij,hj,by simpa [trim_up,up_inj] using he⟩
    · have h := no i hi
      simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,
        and_true] at h
      simp only [groups,Function.comp_apply,trim_up,List.nodup_cons,List.mem_cons,List.not_mem_nil,
        or_false,not_or,List.nodup_nil,and_true,up_inj] at hh
      exact False.elim (hh ⟨h.1.2,h.2.2⟩)
    · simp [groups,trim_up,pole_off] at hh
    · exact False.elim (hij.ne (poles_inj k i j hi hj he))
  · rintro (⟨i,j,hij,hj,he⟩|⟨i,hi,hh⟩)
    · exact .inl ⟨i,j,hij,hj,by simp [he]⟩
    · exact False.elim (hh (no i hi))

#print axioms poles_inj
#print axioms up_collision


def spWinner (I : Input) (k : ℕ) (p : ℕ → Bars.Vertex) (a b c d0 : Bars.Vertex) :=
  Bars.Spatial pole k 1 I.rotations I.m p a b c d0 ∧
  mult (k+1) * Hull.T2 I.γ < volume (k+1) I.m p a b c d0

lemma up_winner (I : Input) (k : ℕ) (p : ℕ → Plane) (a b c d0 : Plane)
    (good : winner I p a b c d0) :
    spWinner I k (up ∘ p) (up a) (up b) (up c) (up d0) := by
  constructor
  · rw [Bars.spatial_iff pole pole_pos.ne' _ (by norm_num)]
    exact ⟨⟨fun _ _ _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl⟩,good.1⟩
  · exact mul_lt_mul_of_pos_left good.2 (mult_pos (k+1))

def SpObserved (m k : ℕ) (p : ℕ → Bars.Vertex) (a b c d0 : Bars.Vertex)
    (v : Plane) (e : ℝ) (W : ℕ → Bars.Vertex) (tA tB tC tD : Bars.Vertex)
    (P : ℕ → Bars.Vertex) :=
  (∀ i ≤ m, Bars.spatialDist k (liftShift v (p i)) (W i) ≤ Bars.R₀*e) ∧
  Bars.spatialDist k (liftShift v a) tA ≤ Bars.R₀*e ∧
  Bars.spatialDist k (liftShift v b) tB ≤ Bars.R₀*e ∧
  Bars.spatialDist k (liftShift v c) tC ≤ Bars.R₀*e ∧
  Bars.spatialDist k (liftShift v d0) tD ≤ Bars.R₀*e ∧
  (∀ i ≤ k+1, Bars.spatialDist k (liftShift v (fixedPole k i)) (P i) ≤ Bars.R₀*e)

/-- The extra coordinates of the poles are held exact. Their in-plane observations
    use the observation of the planar centre. This is an allowed adversary, with
    no dimension factor in the error. -/
def raised (k : ℕ) (t : Plane) (i : ℕ) : Bars.Vertex := (t,(fixedPole k i).2)

lemma obs_spatial {p : ℕ → Plane} {a b c d0 v : Plane} {e : ℝ}
    {W : ℕ → Plane} {T : Extra → Plane}
    (obs : Observed m p a b c d0 v e W T) (k : ℕ) :
    SpObserved m k (up ∘ p) (up a) (up b) (up c) (up d0) v e (up ∘ W)
      (up (T .a)) (up (T .b)) (up (T .c)) (up (T .d)) (raised k (T .centre)) := by
  have hd (x y : Plane) : Bars.spatialDist k (liftShift v (up x)) (up y) = d (shift v x) y :=
    same_normal k _ _ _
  simp only [SpObserved,Function.comp_apply,hd]
  refine ⟨obs.1,obs.2 .a,obs.2 .b,obs.2 .c,obs.2 .d,fun i _ => ?_⟩
  exact (same_normal k _ _ _).le.trans (obs.2 .centre)

def SpIdentifies (I : Input) (k : ℕ) (e : ℝ) :=
  ∃ read : (ℕ → Bars.Vertex) → Bars.Vertex → Bars.Vertex → Bars.Vertex →
      Bars.Vertex → (ℕ → Bars.Vertex) → Bool,
    ∀ p a b c d0, spWinner I k p a b c d0 → ∀ v W tA tB tC tD P,
      SpObserved I.m k p a b c d0 v e W tA tB tC tD P →
      (read W tA tB tC tD P = true ↔ spCollision k I.m p a b c d0)

lemma planar_of_spatial (I : Input) (odd : ∃ t, I.m = 2*t+1) (k : ℕ) (e : ℝ) :
    SpIdentifies I k e → Identifies I e := by
  rintro ⟨read,hr⟩
  refine ⟨fun W T => read (up ∘ W) (up (T .a)) (up (T .b)) (up (T .c)) (up (T .d))
    (raised k (T .centre)),?_⟩
  intro p a b c d0 win v W T obs
  exact (hr _ _ _ _ _ (up_winner I k p a b c d0 win) _ _ _ _ _ _ _ (obs_spatial obs k)).trans
    (up_collision I k p a b c d0 win odd)

/-- A single order obstructs exact yes/no classification with the same relative
    threshold simultaneously in the plane and in all of the lifted dimensions. -/
theorem all_dimensions (G : Inc U n) (a b : E n) (hne : a ≠ b) :
    let t := Fintype.card (Box U n)
    ∃ (o : ℕ → Col U n) (h : Codes.Ordered (2*t+1) o),
      (∃ q : ℚ, (setup G h).Admissible q) ∧
      ∀ (q : ℝ) (ha : (setup G h).Admissible q) (e : ℝ),
        1/2 + 3227*(setup G h).s/100 ≤ e →
        ¬Identifies ((setup G h).book q ha) e ∧
        ∀ k, ¬SpIdentifies ((setup G h).book q ha) k e := by
  obtain ⟨o,h,hex,hn⟩ := upper G a b hne
  refine ⟨o,h,hex,fun q ha e he => ⟨hn q ha e he,fun k hsp => ?_⟩⟩
  exact hn q ha e he (planar_of_spatial _ ⟨Fintype.card (Box U n),rfl⟩ k e hsp)

#print axioms up_winner
#print axioms obs_spatial
#print axioms planar_of_spatial
#print axioms all_dimensions


/- Common rescaling. Winner predicates use the original (unscaled) coordinates.
   True observations, reported positions and absolute error are in the new units.
   This transfer is independent of the particular denominator-clearing factor. -/

def stretch (Q : ℝ) (x : Bars.Vertex) : Bars.Vertex :=
  (Bars.scale Q x.1,fun j => Q*x.2 j)
lemma dot_stretch (Q : ℝ) (x y : Bars.Vec) (k : ℕ) :
    Bars.dot k (fun j => Q*x j) (fun j => Q*y j) = Q^2 * Bars.dot k x y := by
  induction k with
  | zero => simp [Bars.dot]
  | succ k ih => rw [Bars.dot,ih,Bars.dot]; ring

lemma stretch_distance {Q : ℝ} (h : 0 < Q) (k : ℕ) (x y : Bars.Vertex) :
    Bars.spatialDist k (stretch Q x) (stretch Q y) = Q * Bars.spatialDist k x y := by
  have hw : Bars.residual 1 (stretch Q x).2 (stretch Q y).2 =
      fun j => Q * Bars.residual 1 x.2 y.2 j := by
    funext j
    simp [Bars.residual,stretch,mul_sub]
  unfold Bars.spatialDist
  rw [hw,dot_stretch]
  simp only [stretch,Bars.d_scale h.le,mul_pow,← mul_add]
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq h.le]

def ScaledIdentifies (I : Input) (Q e : ℝ) :=
  ∃ read : (ℕ → Plane) → (Extra → Plane) → Bool, ∀ p a b c d0, winner I p a b c d0 →
    ∀ (v : Plane) (W : ℕ → Plane) (T : Extra → Plane),
    (∀ i ≤ I.m, d (Bars.scale Q (shift v (p i))) (W i) ≤ (Q*Bars.R₀)*e) →
    (∀ j, d (Bars.scale Q (shift v (anchors a b c d0 j))) (T j) ≤ (Q*Bars.R₀)*e) →
    (read W T = true ↔ collision I.m p a b c d0)

def ScaledSpIdentifies (I : Input) (k : ℕ) (Q e : ℝ) :=
  ∃ read : (ℕ → Bars.Vertex) → Bars.Vertex → Bars.Vertex → Bars.Vertex →
      Bars.Vertex → (ℕ → Bars.Vertex) → Bool,
    ∀ p a b c d0, spWinner I k p a b c d0 → ∀ (v : Plane)
      (W : ℕ → Bars.Vertex) (tA tB tC tD : Bars.Vertex) (P : ℕ → Bars.Vertex),
    (∀ i ≤ I.m, Bars.spatialDist k (stretch Q (liftShift v (p i))) (W i) ≤ (Q*Bars.R₀)*e) →
    Bars.spatialDist k (stretch Q (liftShift v a)) tA ≤ (Q*Bars.R₀)*e →
    Bars.spatialDist k (stretch Q (liftShift v b)) tB ≤ (Q*Bars.R₀)*e →
    Bars.spatialDist k (stretch Q (liftShift v c)) tC ≤ (Q*Bars.R₀)*e →
    Bars.spatialDist k (stretch Q (liftShift v d0)) tD ≤ (Q*Bars.R₀)*e →
    (∀ i ≤ k+1, Bars.spatialDist k (stretch Q (liftShift v (fixedPole k i))) (P i) ≤ (Q*Bars.R₀)*e) →
    (read W tA tB tC tD P = true ↔ spCollision k I.m p a b c d0)

lemma undo_scale (I : Input) {Q : ℝ} (h : 0 < Q) (e : ℝ) :
    ScaledIdentifies I Q e → Identifies I e := by
  rintro ⟨read,hr⟩
  have enough (x y : Plane) (hu : d x y ≤ Bars.R₀*e) :
      d (Bars.scale Q x) (Bars.scale Q y) ≤ Q*Bars.R₀*e := by
    rw [Bars.d_scale h.le,mul_assoc]
    exact mul_le_mul_of_nonneg_left hu h.le
  refine ⟨fun W T => read (Bars.scale Q ∘ W) (Bars.scale Q ∘ T),?_⟩
  intro p a b c d0 hw v W T ho
  exact hr p a b c d0 hw v (Bars.scale Q ∘ W) (Bars.scale Q ∘ T)
    (fun i hi => enough _ _ (ho.1 i hi)) (fun j => enough _ _ (ho.2 j))

lemma undo_spatial_scale (I : Input) (k : ℕ) {Q : ℝ} (h : 0 < Q) (e : ℝ) :
    ScaledSpIdentifies I k Q e → SpIdentifies I k e := by
  rintro ⟨read,hr⟩
  have enough (x y : Bars.Vertex) (hu : Bars.spatialDist k x y ≤ Bars.R₀*e) :
      Bars.spatialDist k (stretch Q x) (stretch Q y) ≤ Q*Bars.R₀*e := by
    rw [stretch_distance h,mul_assoc]
    exact mul_le_mul_of_nonneg_left hu h.le
  refine ⟨fun W a b c d0 P => read (stretch Q ∘ W) (stretch Q a) (stretch Q b)
    (stretch Q c) (stretch Q d0) (stretch Q ∘ P),?_⟩
  intro p a b c d0 hw v W tA tB tC tD P ho
  obtain ⟨hc,ha,hb,hc',hd,hp⟩ := ho
  exact hr p a b c d0 hw v (stretch Q ∘ W) (stretch Q tA) (stretch Q tB) (stretch Q tC)
    (stretch Q tD) (stretch Q ∘ P) (fun i hi => enough _ _ (hc i hi)) (enough _ _ ha)
    (enough _ _ hb) (enough _ _ hc') (enough _ _ hd) (fun i hi => enough _ _ (hp i hi))

theorem all_scales (G : Inc U n) (a b : E n) (hne : a ≠ b) :
    let t := Fintype.card (Box U n)
    ∃ (o : ℕ → Col U n) (h : Codes.Ordered (2*t+1) o),
      (∃ q : ℚ, (setup G h).Admissible q) ∧
      ∀ (q : ℝ) (ha : (setup G h).Admissible q) (e : ℝ),
        1/2 + 3227*(setup G h).s/100 ≤ e →
        ∀ Q : ℝ, 0 < Q →
        ¬ScaledIdentifies ((setup G h).book q ha) Q e ∧
        ∀ k, ¬ScaledSpIdentifies ((setup G h).book q ha) k Q e := by
  obtain ⟨o,h,hex,hn⟩ := all_dimensions G a b hne
  refine ⟨o,h,hex,fun q ha e he Q hQ => ?_⟩
  obtain ⟨hp,hs⟩ := hn q ha e he
  exact ⟨fun hh => hp (undo_scale _ hQ e hh),fun k hh => hs k (undo_spatial_scale _ k hQ e hh)⟩

#print axioms stretch_distance
#print axioms all_scales

#print axioms D_distance
#print axioms D_close
#print axioms winning
#print axioms collision_iff
end
end SignedWalk.Circle.Radix.AdverseNoise

