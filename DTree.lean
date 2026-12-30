import FlexMotion

/-!
The labelled graph, its orientation and the exact bar lengths. In dimension
k+2 it has k+1 poles and a tree on m+5 labels. No copy of V₀ occurs among
the pole labels. The numbering starts with the poles, V₀ and A, followed by
V₁,…,Vₘ and the remaining three auxiliary vertices.
-/
namespace SignedWalk.Circle.Radix.DTree
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
open Physical
variable {k m : ℕ}

abbrev Node (k m : ℕ) := Fin (k+1) ⊕ Ix m

def root (m : ℕ) : Ix m := idx m 0 (Nat.zero_le _)

def parent : Ix m → Ix m
  | .inl i => idx m (i.val-1) (by omega)
  | .inr j => if j = 2 then .inr 0 else if j = 3 then idx m m le_rfl else root m

def place : Ix m → ℕ
  | .inl i => if i.val = 0 then 0 else i.val+1
  | .inr j => if j.val = 0 then 1 else m+1+j.val

def rank : Node k m → ℕ
  | .inl i => i.val
  | .inr u => k+1+place u

lemma place_lt (x : Ix m) : place x < m+5 := by
  cases x <;> simp only [place] <;> split <;> omega

lemma place_inj : Function.Injective (place (m := m)) := by
  rintro (i|i) (j|j) h <;> simp only [place] at h <;>
    simp [Fin.ext_iff] <;>
    split_ifs at h <;> omega

lemma rank_lt (x : Node k m) : rank x < k+m+6 := by
  rcases x with i|u
  · simp only [rank]; omega
  · simp only [rank]; have := place_lt u; omega

lemma rank_inj : Function.Injective (rank (k := k) (m := m)) := by
  rintro (i|u) (j|v) h <;> simp only [rank] at h
  · exact congrArg Sum.inl (Fin.ext h)
  · omega
  · omega
  · exact congrArg Sum.inr (place_inj (Nat.add_left_cancel h))

theorem card_node (k m : ℕ) : Fintype.card (Node k m) = k+m+6 := by
  simp only [Node,Ix,Fintype.card_sum,Fintype.card_fin]; omega

def order (k m : ℕ) : Node k m ≃ Fin (k+m+6) :=
  Equiv.ofBijective (fun x => ⟨rank x,rank_lt x⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ h => rank_inj (congrArg Fin.val h),by rw [card_node,Fintype.card_fin]⟩)

def Oriented : Node k m → Node k m → Prop
  | .inl i, .inl j => i.val < j.val
  | .inl _, .inr _ => True
  | .inr _, .inl _ => False
  | .inr u, .inr v => v ≠ root m ∧ u = parent v

def Adj (x y : Node k m) := Oriented x y ∨ Oriented y x

abbrev Bar (k m : ℕ) := {e : Node k m × Node k m // Oriented e.1 e.2}

theorem branch (u v : Ix m) :
    (v ≠ root m ∧ u = parent v) ↔ Direct.Flex.tree m u v := by
  constructor
  · rintro ⟨hne,rfl⟩
    rcases v with ⟨i,hi⟩|j
    · cases i with
      | zero => exact (hne rfl).elim
      | succ i => exact .inl ⟨i,by omega,rfl,rfl⟩
    · fin_cases j
      · exact .inr (.inl ⟨rfl,rfl⟩)
      · exact .inr (.inr (.inl ⟨rfl,rfl⟩))
      · exact .inr (.inr (.inr (.inl ⟨rfl,rfl⟩)))
      · exact .inr (.inr (.inr (.inr ⟨rfl,rfl⟩)))
  · rintro (⟨i,hi,rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact ⟨by simp [idx,root,Fin.ext_iff],rfl⟩
    all_goals exact ⟨by simp [root,idx],rfl⟩

open Bars in
def radial (k : ℕ) : Ix m → ℝ
  | .inl _ => if k=0 then R₀ else 365*H/c
  | .inr j =>
    if j=0 then (if k=0 then a else 348)
    else if j=2 then (if k=0 then c else 373)
    else (if k=0 then b else 373*H/c)

open Bars in
def branchLength (Q : ℝ) (rot : ℕ → State) : Ix m → ℝ
  | .inl i => Q*R₀*chord (rot (i.val-1))
  | .inr j =>
    if j=0 then Q*(373*a/c)
    else if j=2 then Q*365
    else Q*(348*H/c)

/-- Only ordered endpoints are used. Lengths are physical, not squared. -/
def distance (Q : ℝ) (rot : ℕ → State) : Node k m → Node k m → ℝ
  | .inl i, .inl j => Q*(252*Bars.segment IntegerBars.ω (k-1) i.val j.val)
  | .inl _, .inr v => Q*radial k v
  | .inr _, .inr v => branchLength Q rot v
  | .inr _, .inl _ => 0

def length (Q : ℝ) (rot : ℕ → State) (e : Bar k m) : ℝ :=
  distance Q rot e.val.1 e.val.2

open IntegerBars in
lemma radial_mem (k : ℕ) (v : Ix m) : radial k v ∈ constants := by
  rcases v with i|j <;> simp only [radial] <;> split_ifs <;> simp [constants]

open IntegerBars in
theorem length_spec {I : Input} {k u : ℕ} {P : ℝ → Prop}
    (fixed : ∀ x ∈ constants, P (u*x))
    (poles : ∀ i j : ℕ, i < j → j ≤ k → P (u*(252 * Bars.segment ω (k-1) i j)))
    (chain : ∀ i < I.m, P (u*Bars.R₀ * Bars.chord (I.rotations i)))
    (e : Bar k I.m) : P (length u I.rotations e) := by
  rcases e with ⟨⟨i|x,j|y⟩,h⟩
  · exact poles i.val j.val h (by omega)
  · exact fixed _ (radial_mem k y)
  · exact False.elim h
  · rcases (branch x y).mp h with
      ⟨i,hi,rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact chain i hi
    · exact fixed (373*Bars.a/Bars.c) (by simp [constants])
    · exact fixed (348*Bars.H/Bars.c) (by simp [constants])
    · exact fixed 365 (by simp [constants])
    · exact fixed (348*Bars.H/Bars.c) (by simp [constants])

open IntegerBars in
theorem length_positive {I : Input} {k u : ℕ} (h : Rescaled I k u) (e : Bar k I.m) :
    PositiveInteger (length u I.rotations e) :=
  length_spec (I := I) h.positive.1 h.positive.2.1 h.positive.2.2.1 e

#print axioms order
#print axioms branch
#print axioms length_spec
#print axioms length_positive
end
end SignedWalk.Circle.Radix.DTree

