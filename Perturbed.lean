/-
Specialisation of the two error estimates to coordinate rotations.
All lengths and errors are normalized by the circle radius.
-/
import Circle

namespace SignedWalk.Circle
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

def firstView (t : ℕ → State) := view J t (0,0)
def secondView (t : ℕ → State) := view J t (0,1)

theorem aligned (t : ℕ → State) : Align (firstView t) (secondView t) := by
  constructor
  · norm_num [firstView,secondView,view,shift,spins,start,ambient,d,J]
  · intro b
    cases b <;> norm_num [firstView,secondView,view,shift,spins,start,act,sense,bar,ambient,d,J]

/-- Any ambient space with the same distances on the true chain is allowed. -/
theorem coordinate_lower {t : ℕ → State} {X : Type}
    {G : Gauge X} {F : Frame (spins J t) G}
    {s : Word} {m : ℕ} {u e : ℝ} {W : ℕ → X}
    (noise : Noise F s W m e)
    (small : cost (spins J t) m < 3227 * u / 100)
    (safe : e ≤ 1 / 2 - 3227 * u / 200)
    {a b : ℕ} (ha : a ≤ m) (hb : b ≤ m) :
    detect (spins J t) G W a b = true ↔
      F.f (walk (spins J t) s a) = F.f (walk (spins J t) s b) := by
  apply finite_lower noise small _ ha hb
  simpa [spins,J] using safe

/-- Each extra label lies within 0.2625 u of its own fixed ideal location
before translation. The two ideal locations agree. -/
theorem extra_shift (u e : ℝ) (hu : 0 ≤ u) (large : 1/2+3227*u/100 ≤ e)
    (a b c : Plane) (ha : d a c ≤ (252/240)*u/4) (hb : d b c ≤ (252/240)*u/4) :
    d a (shift (0,1) b) ≤ 2*e := by
  have move : d b (shift (0,1) b) = 1 := by
    apply deq _ _ _ (by norm_num)
    simp [shift]
  have v := triangle a c b
  rw [symm c b] at v
  linarith [triangle a b (shift (0,1) b)]

theorem coordinate_upper {A : Type} {t : ℕ → State} {u e : ℝ} {s w : Word} {p : ℕ}
    (hu : 0 ≤ u) (a : Paired s p) (b : Paired w p)
    (first : ∀ j, j ≤ p → s (2*j) = true)
    (small : cost (spins J t) (2*p+1) ≤ 3227 * u / 100)
    (large : 1/2 + 3227 * u / 100 ≤ e)
    (x y base : A → Plane)
    (left : ∀ j, d (x j) (base j) ≤ (252/240)*u/4)
    (right : ∀ j, d (y j) (base j) ≤ (252/240)*u/4) :
    ¬ ∃ classify : (ℕ → Plane) → (A → Plane) → Bool,
       (∀ W T, Noise (firstView t) s W (2*p+1) e → (∀ j, d (x j) (T j) ≤ e) →
          classify W T = true) ∧
       (∀ W T, Noise (secondView t) w W (2*p+1) e →
          (∀ j, d (shift (0,1) (y j)) (T j) ≤ e) → classify W T = false) := by
  apply finite_upper a b first (aligned t) small _ x (fun j => shift (0,1) (y j))
    (fun j => extra_shift u e hu large _ _ _ (left j) (right j)) mid
    (fun p q => half p q e)
  simpa [spins,J] using large

#print axioms coordinate_lower
#print axioms coordinate_upper
end
end SignedWalk.Circle

