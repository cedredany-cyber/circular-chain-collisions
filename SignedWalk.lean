module

/-
Daniel Kanaan, 2026. A metric decoding theorem for signed quarter turns.
Proof development with OpenAI ChatGPT and Codex. Lean 4.36.
-/
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section
namespace SignedWalk
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {Z X : Type}

structure Gauge (X : Type) where
  d : X → X → ℝ
  self : ∀ x, d x x = 0
  symm : ∀ x y, d x y = d y x
  tri : ∀ x y z, d x z ≤ d x y + d y z

/-- State space Z, e.g. a circle. X, the ambient observation space, can be larger.
The actual turn at site i is allowed to be any transformation uniformly
close to its ideal turn. Reflection symmetry is used for collision recovery. -/
structure Model (Z : Type) where
  metric : Gauge Z
  start : Z
  radius : ℝ
  q : Bool → Z → Z
  turn : ℕ → Bool → Z → Z
  mirror : Z → Z
  budget : ℕ → ℝ
  qdist : ∀ s x y, metric.d (q s x) (q s y) = metric.d x y
  cancel : ∀ s x, q (!s) (q s x) = x
  opposite : ∀ s x, metric.d x (q s (q s x)) = 2*radius
  defect : ∀ i s x, metric.d (turn i s x) (q s x) ≤ budget i
  nonneg : ∀ i, 0 ≤ budget i
  invol : ∀ x, mirror (mirror x) = x
  fixed : mirror start = start
  conjugate : ∀ i s x, turn i (!s) (mirror x) = mirror (turn i s x)

structure Frame (M : Model Z) (D : Gauge X) where
  f : Z → X
  inj : ∀ x y, f x = f y → x = y
  iso : ∀ x y, D.d (f x) (f y) = M.metric.d x y

abbrev Word := ℕ → Bool

def walk (M : Model Z) (s : Word) : ℕ → Z
  | 0 => M.start
  | i+1 => M.turn i (s i) (walk M s i)

def ideal (M : Model Z) (s : Word) : ℕ → Z
  | 0 => M.start
  | i+1 => M.q (s i) (ideal M s i)

def cost (M : Model Z) : ℕ → ℝ
  | 0 => 0
  | i+1 => cost M i + M.budget i

theorem cost_mono (M : Model Z) {i m : ℕ} (hi : i ≤ m) :
    cost M i ≤ cost M m := by
  induction m with
  | zero =>
    have : i = 0 := by omega
    subst i
    exact le_rfl
  | succ m ih =>
    by_cases h : i = m + 1
    · subst i; exact le_rfl
    · have h₁ := ih (by omega)
      have h₂ := M.nonneg m
      rw [cost]
      linarith

theorem adjacent_cost (M : Model Z) {m i : ℕ} (hi : i+1 < m) :
    M.budget i + M.budget (i+1) ≤ cost M m := by
  have a := cost_mono M (i := 0) (m := i) (Nat.zero_le i)
  have b := cost_mono M (i := i+2) (m := m) (by omega)
  rw [cost] at a
  rw [cost, cost] at b
  linarith

theorem track (M : Model Z) (s : Word) (i : ℕ) :
    M.metric.d (walk M s i) (ideal M s i) ≤ cost M i := by
  induction i with
  | zero => rw [walk, ideal, cost, M.metric.self]
  | succ i ih =>
    rw [walk, ideal, cost]
    have a := M.defect i (s i) (walk M s i)
    have t := M.metric.tri (M.turn i (s i) (walk M s i)) (M.q (s i) (walk M s i))
      (M.q (s i) (ideal M s i))
    rw [M.qdist] at t
    linarith

theorem two_steps (M : Model Z) (s : Word) (i : ℕ) :
    M.metric.d (walk M s (i+2)) (M.q (s (i+1)) (M.q (s i) (walk M s i))) ≤
      M.budget i + M.budget (i+1) := by
  rw [walk]
  have u := M.defect (i+1) (s (i+1)) (walk M s (i+1))
  have v := M.defect i (s i) (walk M s i)
  have t := M.metric.tri (M.turn (i+1) (s (i+1)) (walk M s (i+1)))
    (M.q (s (i+1)) (walk M s (i+1))) (M.q (s (i+1)) (M.q (s i) (walk M s i)))
  rw [M.qdist] at t
  rw [walk] at t u ⊢
  linarith

theorem perturb (D : Gauge X) (x y u v : X) (e f : ℝ)
    (a : D.d x u ≤ e) (b : D.d y v ≤ f) :
    D.d x y ≤ D.d u v + e + f ∧ D.d u v ≤ D.d x y + e + f := by
  have h := D.tri x u y
  have h₁ := D.tri u v y
  have h₂ := D.tri u x v
  have h₃ := D.tri x y v
  rw [D.symm v y] at h₁
  rw [D.symm u x] at h₂
  constructor <;> linarith

def Noise {M : Model Z} {D : Gauge X} (F : Frame M D)
    (s : Word) (W : ℕ → X) (m : ℕ) (e : ℝ) : Prop :=
  ∀ i, i ≤ m → D.d (F.f (walk M s i)) (W i) ≤ e

/-- The allowable error is controlled by adjacent defects, not the full sum. -/
theorem read_pair {M : Model Z} {D : Gauge X} {F : Frame M D}
    {s : Word} {m i : ℕ} {e : ℝ} {W : ℕ → X}
    (hi : i+1 < m) (noise : Noise F s W m e)
    (gap : M.budget i + M.budget (i+1) + 2*e < M.radius) :
    M.radius < D.d (W i) (W (i+2)) ↔ s i = s (i+1) := by
  have p := perturb D _ _ _ _ e e (noise i (by omega)) (noise (i+2) (by omega))
  rw [F.iso] at p
  have t := two_steps M s i
  have u := perturb M.metric _ _ _ _ 0 _ (le_of_eq (M.metric.self (walk M s i))) t
  by_cases h : s i = s (i+1)
  · rw [← h, M.opposite] at u
    exact iff_of_true (by linarith) h
  · have ne : s (i+1) = !(s i) := by cases a : s i <;> cases b : s (i+1) <;> simp_all
    rw [ne, M.cancel, M.metric.self] at u
    exact iff_of_false (by linarith) h

def orient (b s : Bool) : Bool := if b then s else !s

def decode (r : ℝ) (D : Gauge X) (W : ℕ → X) : Word
  | 0 => true
  | i+1 => if r < D.d (W i) (W (i+2)) then decode r D W i else !(decode r D W i)

theorem signs {M : Model Z} {D : Gauge X} {F : Frame M D}
    {s : Word} {m : ℕ} {e : ℝ} {W : ℕ → X}
    (noise : Noise F s W m e)
    (gap : ∀ i, i+1 < m → M.budget i + M.budget (i+1) + 2*e < M.radius)
    {i : ℕ} (hi : i < m) : decode M.radius D W i = orient (s 0) (s i) := by
  induction i with
  | zero => rw [decode]; cases s 0 <;> rfl
  | succ i ih =>
    rw [decode, ih (by omega)]
    have cut := read_pair hi noise (gap i hi)
    by_cases h : s i = s (i+1)
    · rw [ite_eq_left (cut.mpr h), h]
    · rw [ite_eq_right (mt cut.mp h)]
      cases a : s 0 <;> cases b : s i <;> cases c : s (i+1) <;> simp_all [orient]

theorem reconstruction {M : Model Z} {D : Gauge X} {F : Frame M D}
    {s : Word} {m : ℕ} {e : ℝ} {W : ℕ → X}
    (noise : Noise F s W m e)
    (gap : ∀ i, i+1 < m → M.budget i + M.budget (i+1) + 2*e < M.radius)
    {j : ℕ} (hj : j ≤ m) :
    walk M (decode M.radius D W) j =
      (if s 0 then walk M s j else M.mirror (walk M s j)) := by
  induction j with
  | zero => simp [walk,M.fixed]
  | succ i ih =>
    rw [walk, signs noise gap (i:=i) (by omega), ih (by omega),walk]
    cases s 0 <;> simp [orient,M.conjugate]

def detect [DecidableEq Z] (M : Model Z) (D : Gauge X)
    (W : ℕ → X) (a b : ℕ) : Bool :=
  decide (walk M (decode M.radius D W) a = walk M (decode M.radius D W) b)

/-- Neither an integer-return oracle nor a dominance hypothesis is needed. -/
theorem collision [DecidableEq Z]
    {M : Model Z} {D : Gauge X} {F : Frame M D}
    {s : Word} {m : ℕ} {e : ℝ} {W : ℕ → X}
    (noise : Noise F s W m e)
    (gap : ∀ i, i+1 < m → M.budget i + M.budget (i+1) + 2*e < M.radius)
    {a b : ℕ} (ha : a ≤ m) (hb : b ≤ m) :
    detect M D W a b = true ↔ F.f (walk M s a) = F.f (walk M s b) := by
  unfold detect
  rw [decide_eq_true_eq,reconstruction noise gap ha,reconstruction noise gap hb]
  have inject : ∀ x y, M.mirror x = M.mirror y → x = y := by
    intro x y he
    have := congrArg M.mirror he
    rwa [M.invol, M.invol] at this
  have h := F.inj (walk M s a) (walk M s b)
  cases s 0 <;> simp only [Bool.false_eq_true, ite_false, ite_true]
  · exact ⟨fun t => congrArg F.f (inject _ _ t), fun t => congrArg M.mirror (h t)⟩
  · exact ⟨congrArg F.f, h⟩

end
end SignedWalk
