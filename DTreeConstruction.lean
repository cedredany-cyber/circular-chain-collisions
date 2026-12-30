import DTree

/-!
A witness for the usual recursive d-tree definition. The iff in the last
field specifies every edge to an earlier vertex, forbidding extra edges.
-/
namespace SignedWalk.Circle.Radix.DTree
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
open Physical
variable {k m : ℕ}

def Clique {X : Type} (R : X → X → Prop) (s : Finset X) :=
  ∀ x ∈ s, ∀ y ∈ s, x ≠ y → R x y

structure Construction {X : Type} (d : ℕ) {n : ℕ} (R : X → X → Prop)
    (enumerate : X ≃ Fin n) : Prop where
  symmetric : ∀ x y, R x y → R y x
  loopless : ∀ x, ¬ R x x
  initial : ∃ s : Finset X, s.card = d+1 ∧ Clique R s ∧
    ∀ x, x ∈ s ↔ (enumerate x).val < d+1
  attach : ∀ y, d+1 ≤ (enumerate y).val →
    ∃ s : Finset X, s.card = d ∧ Clique R s ∧
      ∀ x, x ∈ s ↔ (enumerate x).val < (enumerate y).val ∧ R x y

lemma earlier {x y : Node k m} (h : Oriented x y) : rank x < rank y := by
  rcases x with i|u <;> rcases y with j|v
  · exact h
  · simp only [rank]; omega
  · exact False.elim h
  · rcases (branch u v).mp h with
      ⟨i,hi,rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      simp [rank,place,idx] <;> split_ifs <;> omega

theorem oriented_iff (x y : Node k m) :
    Oriented x y ↔ rank x < rank y ∧ Adj x y :=
  ⟨fun h => ⟨earlier h,.inl h⟩,
   fun ⟨h,h'⟩ => h'.resolve_right (fun h'' => Nat.lt_asymm h (earlier h''))⟩

theorem loopless (x : Node k m) : ¬ Adj x x := by
  intro h
  exact Nat.lt_irrefl _ (earlier (h.elim id id))

def Ends (e : Bar k m) (x y : Node k m) :=
  e.val = (x,y) ∨ e.val = (y,x)

lemma ends_unique {x y : Node k m} (h : Oriented x y) {e : Bar k m} (he : Ends e x y) :
    e = ⟨(x,y),h⟩ := by
  rcases e with ⟨p,ho⟩
  change p = (x,y) ∨ p = (y,x) at he
  rcases he with rfl|rfl
  · rfl
  · exact False.elim (Nat.lt_asymm (earlier h) (earlier ho))

/-- Unordered endpoints determine exactly one bar. -/
theorem one_bar (x y : Node k m) :
    Adj x y ↔ ∃! e : Bar k m, Ends e x y := by
  constructor
  · rintro (h|h)
    · exact ⟨⟨(x,y),h⟩,.inl rfl,fun _ he => ends_unique h he⟩
    · exact ⟨⟨(y,x),h⟩,.inr rfl,fun _ he => ends_unique h (Or.symm he)⟩
  · rintro ⟨⟨p,hp⟩,he,_⟩
    change p = (x,y) ∨ p = (y,x) at he
    rcases he with rfl|rfl
    · exact .inl hp
    · exact .inr hp

def poles (k m : ℕ) : Finset (Node k m) := Finset.univ.image Sum.inl
def support (k : ℕ) (u : Ix m) : Finset (Node k m) := insert (.inr u) (poles k m)
def initial (k m : ℕ) : Finset (Node k m) :=
  insert (.inr (.inr 0)) (support k (root m))

lemma card_support (k : ℕ) (u : Ix m) : (support k u).card = k+2 := by
  rw [support, Finset.card_insert_of_notMem (by simp [poles]), poles,
    Finset.card_image_of_injective _ Sum.inl_injective,
    Finset.card_univ,Fintype.card_fin]

lemma pole_adj (i : Fin (k+1)) (x : Node k m) (hne : .inl i ≠ x) :
    Adj (.inl i) x := by
  rcases x with j|v
  · have h : i.val ≠ j.val := fun he => hne (congrArg Sum.inl (Fin.ext he))
    exact Nat.lt_or_gt_of_ne h
  · exact .inl trivial

lemma in_support (u : Ix m) (x : Node k m) :
    x ∈ support k u ↔ x = .inr u ∨ ∃ i, .inl i = x := by
  simp [support,poles]

lemma clique_support (k : ℕ) (u : Ix m) : Clique Adj (support k u) := by
  intro x hx y hy hne
  rcases (in_support _ _).mp hx with rfl|⟨i,rfl⟩
  · rcases (in_support _ _).mp hy with rfl|⟨j,rfl⟩
    · exact (hne rfl).elim
    · exact Or.symm (pole_adj j _ hne.symm)
  · exact pole_adj i _ hne

lemma first_neighbor (x : Node k m) (hx : x ∈ support k (root m)) :
    Adj x (.inr (.inr 0)) := by
  rcases (in_support _ _).mp hx with rfl|⟨i,rfl⟩
  · exact .inl ⟨by simp [root,idx],rfl⟩
  · exact .inl trivial

lemma clique_initial (k m : ℕ) : Clique Adj (initial k m) := by
  intro x hx y hy hne
  rcases Finset.mem_insert.mp hx with rfl|hx <;>
    rcases Finset.mem_insert.mp hy with rfl|hy
  · exact (hne rfl).elim
  · exact Or.symm (first_neighbor y hy)
  · exact first_neighbor x hx
  · exact clique_support k (root m) x hx y hy hne

lemma mem_initial (x : Node k m) :
    x ∈ initial k m ↔ rank x < k+2+1 := by
  rcases x with i|u|j
  · simp [initial,support,poles,rank]; omega
  · simp [initial,support,poles,root,idx,rank,place,Fin.ext_iff,-Fin.val_eq_zero_iff]
    split_ifs <;> omega
  · simp [initial,support,poles,root,idx,rank,place,Fin.ext_iff,-Fin.val_eq_zero_iff]
    split_ifs <;> omega

theorem construction (k m : ℕ) : Construction (k+2) Adj (order k m) := by
  refine ⟨fun _ _ => Or.symm,loopless,⟨initial k m,?_,clique_initial k m,mem_initial⟩,?_⟩
  · rw [initial,Finset.card_insert_of_notMem
      (by simp [support,poles,root,idx]),card_support]
  · intro y hy
    change k+2+1 ≤ rank y at hy
    rcases y with i|v
    · simp only [rank] at hy; omega
    · have hne : v ≠ root m := by
        intro he
        subst v
        simp [rank,place,root,idx] at hy
      refine ⟨support k (parent v),card_support _ _,clique_support _ _,?_⟩
      intro x
      change x ∈ support k (parent v) ↔ rank x < rank (.inr v) ∧ Adj x (.inr v)
      rw [← oriented_iff]
      cases x <;> simp [support,poles,Oriented,hne]

#print axioms one_bar
#print axioms construction
end
end SignedWalk.Circle.Radix.DTree

