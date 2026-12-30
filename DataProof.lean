import Columns
import Offset
namespace SignedWalk.Circle.Radix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

open Finset
structure Input where
  m : ℕ
  tests : List Row
  seen : List Row
  s : ℝ
  o : State
  hs : 0 < s
  small : s ≤ 1/1000000
  wt : ∀ r ∈ tests, light m 8 r
  tiny : ∀ r ∈ seen, light m 2 r
  off : 0 < δ o
  budget : (m:ℝ)*δ o ≤ after s (tests++seen)/100

namespace Input
variable (I : Input)
def rows := I.tests++I.seen
def rotations := letter I.s (J*I.o) I.rows
def model := spins J I.rotations
def γ := 128 * after I.s I.tests
def err (u : Finset ℕ) (x : Word) :=
  step I.s (I.rows.map (test u x)) (I.o ^ sigma u x)
def good (x : Word) := ∀ r ∈ I.tests, test (range I.m) x r = 0

lemma weights (r : Row) (h : r ∈ I.rows) : light I.m 8 r := by
  rcases List.mem_append.mp h with k|k
  · exact I.wt _ k
  · exact (I.tiny _ k).trans (show (2:ℤ) ≤ 8 by decide)
lemma init : I.s ≤ 1/100 := by linarith [I.small]
lemma budget' : (I.m:ℝ) * δ I.o ≤ after I.s I.rows / 100 := I.budget
lemma cost_lt : cost I.model I.m < 3227 * I.s / 100 :=
  total _ _ _ _ I.hs (by linarith [I.small]) I.weights I.budget
lemma small_cost : cost I.model I.m < 1 / 10000 := by linarith [I.cost_lt,I.small]

variable {u : Finset ℕ}
lemma ticks (x : Word) (hu : u ⊆ range I.m) :
    ((sigma u x).natAbs:ℝ) * δ I.o ≤ after I.s I.rows / 100 :=
  (mul_le_mul_of_nonneg_right (count_bound hu x) (nonneg _)).trans I.budget
lemma ctrl (x : Word) (hu : u ⊆ range I.m) :
    δ (I.o ^ sigma u x) ≤ after I.s I.rows / 100 :=
  (int_bound _ _).trans (I.ticks x hu)
lemma read_bound (x : Word) (hu : u ⊆ range I.m) :
    ∀ n ∈ I.rows.map (test u x), (n.natAbs:ℝ) ≤ 8 := by
  intro n hn
  obtain ⟨r,h,rfl⟩ := List.mem_map.mp hn
  simpa only [Int.cast_ofNat] using bounded hu x (I.weights _ h)
theorem small_error (x : Word) (hu : u ⊆ range I.m) :
    δ (I.err u x) < 1/10000 := by
  have t := tail (I.rows.map (test u x)) I.s (I.o ^ sigma u x) I.hs
    (by linarith [I.small]) 8 (by norm_num) (I.read_bound x hu)
    (by rw [after_map]; linarith [(next_bound I.rows I.s I.hs).1,I.ctrl x hu])
  unfold err
  linarith [I.small]

theorem cancel_iff (x : Word) (hu : u ⊆ range I.m) :
    I.err u x = 1 ↔ (∀ r ∈ I.rows, test u x r = 0) ∧ sigma u x = 0 := by
  have ha := next_bound I.rows I.s I.hs
  unfold err
  rw [vanish _ _ _ I.hs I.init (I.read_bound x hu)
     (by rw [after_map]; linarith [I.ctrl x hu,ha.1]),
     nonzero_power _ _ I.off (by linarith [ha.2,I.ticks x hu,I.small])]
  simp

theorem predicate (x : Word) :
    1-I.γ^2/8 < (I.err (range I.m) x).val.1 ↔ I.good x := by
  have w : ∀ n ∈ I.tests.map (test (range I.m) x), (n.natAbs:ℝ) ≤ 8 := by
    intro n hn
    obtain ⟨r,h,rfl⟩ := List.mem_map.mp hn
    simpa only [Int.cast_ofNat] using bounded (Finset.Subset.refl _) x (I.wt _ h)
  have v : ∀ n ∈ I.seen.map (test (range I.m) x), (n.natAbs:ℝ) ≤ 2 := by
    intro n hn
    obtain ⟨r,h,rfl⟩ := List.mem_map.mp hn
    simpa only [Int.cast_ofNat] using bounded (Finset.Subset.refl _) x (I.tiny _ h)
  have h := I.ctrl x (Finset.Subset.refl _)
  rw [rows,after_append] at h
  have g := height _ _ _ (I.o ^ sigma (range I.m) x) I.hs I.init w v
    (by rw [after_map,after_map];exact h)
  rw [after_map] at g
  unfold err rows good γ
  rw [List.map_append,append,after_map]
  simpa using g

theorem observed {X : Type} {G : Gauge X} {F : Frame I.model G}
    {x : Word} {e : ℝ} {W : ℕ → X}
    (noise : Noise F x W I.m e) (safe : e ≤ 1/2-3227*I.s/200)
    {a b : ℕ} (ha : a ≤ I.m) (hb : b ≤ I.m) :
    detect I.model G W a b = true ↔ F.f (walk I.model x a) = F.f (walk I.model x b) :=
  coordinate_lower noise I.cost_lt safe ha hb
#print axioms predicate
#print axioms observed
#print axioms cancel_iff
end Input

end
end SignedWalk.Circle.Radix
