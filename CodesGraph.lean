/-
A finite one-hot circuit, an equivalent padded 3-CNF, and the complete two-model fibres.
Using a shared forced-false bit lets us implement every prefix by the same gate,
including a singleton and indices not incident at the vertex. No new choices result.
-/
import Codes

namespace Codes.Graph
set_option autoImplicit false
set_option maxHeartbeats 1500000
abbrev E (n : ℕ) := Fin (n+1)
variable {U : Type} {n : ℕ}
abbrev Inc (U : Type) (n : ℕ) := U → E n → Bool

inductive Var (U : Type) (n : ℕ) where
| sel : E n → Var U n
| pref : Option U → E n → Var U n
| off : Var U n
| x : U → Var U n
| z : E n → Var U n
deriving Fintype

inductive Idx (U : Type) (n : ℕ) where
| zero
| left (a : Option U) (i : E n)
| right (a : Option U) (i : E n)
| both (a : Option U) (i : E n)
| excl (i : E n)
| one
| vert (u : U)
| edge (i : E n)
| fwd (u : U) (i : E n)
| rev (u : U) (i : E n)
deriving Fintype

inductive Visible (U : Type) (n : ℕ) where
| sel : E n → Visible U n
| pref : Option U → E n → Visible U n
| off : Visible U n
deriving Fintype

def view : Visible U n → Var U n
| .sel e => .sel e
| .pref a i => .pref a i
| .off => .off

abbrev Val (U : Type) (n : ℕ) := Var U n → Bool
abbrev Col (U : Type) (n : ℕ) := Label (Var U n) (Idx U n)
abbrev GW (U : Type) (n : ℕ) := Word (Var U n) (Idx U n)
def last (n : ℕ) : E n := ⟨n,by omega⟩
def enabled (I : Inc U n) (a : Option U) (i : E n) : Bool :=
  match a with
  | none => true
  | some u => I u i
def input (I : Inc U n) (a : Option U) (i : E n) : Var U n :=
  if enabled I a i then .sel i else .off
def prev (a : Option U) : E n → Var U n
  | ⟨0,_⟩ => .off
  | ⟨i+1,h⟩ => .pref a ⟨i,by omega⟩

def unitC {V : Type} (x : Lit V) : Clause V := (x,x,x)
def two {V : Type} (x y : Lit V) : Clause V := (x,y,y)
def formula (I : Inc U n) : Idx U n → Clause (Var U n)
| .zero => unitC (neg .off)
| .left a i => two (neg (prev a i)) (pos (.pref a i))
| .right a i => two (neg (input I a i)) (pos (.pref a i))
| .both a i => (pos (prev a i),pos (input I a i),neg (.pref a i))
| .excl i => two (neg (prev none i)) (neg (.sel i))
| .one => unitC (pos (.pref none (last n)))
| .vert u => two (neg (.x u)) (pos (.pref (some u) (last n)))
| .edge e => two (neg (.z e)) (pos (.sel e))
| .fwd u i => if I u i then (neg (.sel i),neg (.x u),pos (.z i)) else unitC (neg .off)
| .rev u i => if I u i then (neg (.sel i),pos (.x u),neg (.z i)) else unitC (neg .off)

structure Circuit (I : Inc U n) (v : Val U n) : Prop where
  zero : v .off = false
  gate : ∀ a i, v (.pref a i) = (v (prev a i) || v (input I a i))
  excl : ∀ i, v (.sel i) = true → v (prev none i) = false
  one : v (.pref none (last n)) = true
  vert : ∀ u, v (.x u) = true → v (.pref (some u) (last n)) = true
  edge : ∀ i, v (.z i) = true → v (.sel i) = true
  tie : ∀ u i, I u i = true → v (.sel i) = true → v (.x u) = v (.z i)

private lemma or_cnf (a b c : Bool) :
    ((!a || c || c) = true ∧ (!b || c || c) = true ∧ (a || b || !c) = true)
      ↔ c = (a || b) := by cases a <;> cases b <;> cases c <;> decide
private lemma tie_cnf (a b c : Bool) :
    ((!a || !b || c) = true ∧ (!a || b || !c) = true) ↔
      (a = true → b = c) := by cases a <;> cases b <;> cases c <;> decide
private lemma impl_cnf (a b : Bool) :
    (!a || b || b) = true ↔ (a = true → b = true) := by decide +revert
private lemma exc_cnf (a b : Bool) :
    (!a || !b || !b) = true ↔ (b = true → a = false) := by decide +revert
private lemma unit_cnf (a : Bool) :
    (a || a || a) = true ↔ a = true := by decide +revert

theorem formula_iff (I : Inc U n) (v : Val U n) : Model (formula I) v ↔ Circuit I v := by
  constructor
  · intro h
    refine ⟨?_,fun a i => ?_,fun i => ?_,?_,fun u => ?_,fun i => ?_,fun u i hi => ?_⟩
    · have h0 := h .zero
      simpa [valid,formula,unitC,realLit,neg] using h0
    · exact (or_cnf _ _ _).1 ⟨h (.left a i),h (.right a i),h (.both a i)⟩
    · exact (exc_cnf _ _).1 (h (.excl i))
    · exact (unit_cnf _).1 (h .one)
    · exact (impl_cnf _ _).1 (h (.vert u))
    · exact (impl_cnf _ _).1 (h (.edge i))
    · have hf := h (.fwd u i)
      have hr := h (.rev u i)
      simp only [formula,hi,ite_true] at hf hr
      exact (tie_cnf _ _ _).1 ⟨hf,hr⟩
  · intro h
    have hz : valid v (unitC (neg .off)) = true := by
      simp [valid,unitC,realLit,neg,h.zero]
    intro j
    cases j with
    | zero => exact hz
    | left a i => exact ((or_cnf _ _ _).2 (h.gate a i)).1
    | right a i => exact ((or_cnf _ _ _).2 (h.gate a i)).2.1
    | both a i => exact ((or_cnf _ _ _).2 (h.gate a i)).2.2
    | excl i => exact (exc_cnf _ _).2 (h.excl i)
    | one => exact (unit_cnf _).2 h.one
    | vert u => exact (impl_cnf _ _).2 (h.vert u)
    | edge i => exact (impl_cnf _ _).2 (h.edge i)
    | fwd u i =>
      simp only [formula]
      split
      · exact ((tie_cnf _ _ _).2 (h.tie u i (by assumption))).1
      · exact hz
    | rev u i =>
      simp only [formula]
      split
      · exact ((tie_cnf _ _ _).2 (h.tie u i (by assumption))).2
      · exact hz

def assign (I : Inc U n) (e : E n) (b : Bool) : Val U n
| .off => false
| .sel i => decide (i = e)
| .pref a i => decide (e.val ≤ i.val) && enabled I a e
| .x u => I u e && b
| .z i => decide (i = e) && b

lemma prior (I : Inc U n) (e : E n) (b : Bool) (a : Option U) (i : E n) :
    assign I e b (prev a i) = (decide (e.val < i.val) && enabled I a e) := by
  rcases i with ⟨_|k,h⟩
  · simp [assign,prev]
  · simp [assign,prev]

lemma entry (I : Inc U n) (e : E n) (b : Bool) (a : Option U) (i : E n) :
    assign I e b (input I a i) = (decide (i = e) && enabled I a e) := by
  by_cases h : i = e
  · subst i; cases he : enabled I a e <;> simp [input,he,assign]
  · simp only [input]; split <;> simp [assign,h]

theorem assign_ok (I : Inc U n) (e : E n) (b : Bool) : Model (formula I) (assign I e b) := by
  rw [formula_iff]
  refine ⟨rfl,?_,?_,?_,?_,?_,?_⟩
  · intro a i
    rw [prior,entry]
    simp only [assign]
    cases he : enabled I a e
    · simp
    · simp only [Bool.and_true]
      by_cases h : i = e
      · subst i;simp
      · have hneq : i.val ≠ e.val := fun heq => h (Fin.ext heq)
        have : e.val ≤ i.val ↔ e.val < i.val := by omega
        simp [h,this]
  · intro i hi
    have hi' : i = e := by simpa [assign] using hi
    subst i; rw [prior]; simp
  · have : e.val ≤ n := by omega
    simp [assign,last,enabled,this]
  · intro u hu
    have : e.val ≤ n := by omega
    simpa [assign,last,enabled,this] using (Bool.and_eq_true _ _ |>.mp hu).1
  · intro i hi
    exact (Bool.and_eq_true _ _ |>.mp hi).1
  · intro u i h hi
    have : i = e := by simpa [assign] using hi
    subst i; simp [assign,h]

lemma prefixes {I : Inc U n} {v : Val U n} (h : Circuit I v) (a : Option U) (i : E n) :
    v (.pref a i) = true ↔
      ∃ e : E n, e.val ≤ i.val ∧ enabled I a e = true ∧ v (.sel e) = true := by
  have he (j : E n) : v (input I a j) = true ↔ enabled I a j = true ∧ v (.sel j) = true := by
    cases hj : enabled I a j <;> simp [input,hj,h.zero]
  rcases i with ⟨i,hi⟩
  induction i with
  | zero =>
    rw [h.gate,prev,h.zero,Bool.false_or,he]
    constructor
    · intro hd
      exact ⟨⟨0,hi⟩,le_rfl,hd⟩
    · rintro ⟨e,hl,h1,h2⟩
      have : e = ⟨0,hi⟩ := by
        apply Fin.ext;change e.val = 0;change e.val ≤ 0 at hl; omega
      subst e; exact ⟨h1,h2⟩
  | succ i ih =>
    have hpre := ih (by omega)
    rw [h.gate,Bool.or_eq_true,he,prev]
    constructor
    · rintro (h0 | h1)
      · obtain ⟨e,hl,h1,h2⟩ := hpre.mp h0
        exact ⟨e,by change e.val ≤ i+1; change e.val ≤ i at hl;omega,h1,h2⟩
      · exact ⟨⟨i+1,hi⟩,le_rfl,h1⟩
    · rintro ⟨e,hl,h1,h2⟩
      by_cases hi' : e.val ≤ i
      · exact .inl (hpre.mpr ⟨e,hi',h1,h2⟩)
      · have : e = ⟨i+1,hi⟩ := by
          apply Fin.ext;change e.val = i+1;change e.val ≤ i+1 at hl; omega
        subst e; exact .inr ⟨h1,h2⟩

lemma before_excludes {I : Inc U n} {v : Val U n} (h : Circuit I v) (i j : E n)
    (hi : v (.sel i) = true) (hj : v (.sel j) = true) : ¬ i.val < j.val := by
  intro hij
  have hh := h.excl j hj
  rcases j with ⟨_|k,hk⟩
  · change i.val < 0 at hij;omega
  · change i.val < k+1 at hij
    have hh' : v (.pref none ⟨k,by omega⟩) = true :=
      (prefixes h _ _).2 ⟨i,by change i.val ≤ k;omega,rfl,hi⟩
    rw [prev,hh'] at hh
    contradiction

theorem models_iff (I : Inc U n) (v : Val U n) :
    Model (formula I) v ↔ ∃ e b, v = assign I e b := by
  constructor
  · intro hv
    have h := (formula_iff I v).mp hv
    obtain ⟨e,_,_,he⟩ := (prefixes h none (last n)).mp h.one
    have sel (i : E n) : v (.sel i) = true ↔ i = e := by
      constructor
      · intro hi
        have := before_excludes h i e hi he
        have := before_excludes h e i he hi
        apply Fin.ext;omega
      · rintro rfl; exact he
    have pref (a : Option U) (i : E n) :
        v (.pref a i) = (decide (e.val ≤ i.val) && enabled I a e) := by
      apply Bool.eq_iff_iff.mpr
      simp [prefixes h,sel]
    refine ⟨e,v (.z e),?_⟩
    funext j
    cases j with
    | off => exact h.zero
    | sel i => exact Bool.eq_iff_iff.mpr (by simp [sel,assign])
    | pref a i => exact pref a i
    | x u =>
      cases hx : I u e
      · have hfalse : v (.x u) ≠ true := by
          intro hu
          have hg := h.vert u hu
          simp [pref,enabled,hx] at hg
        simp [assign,hx,Bool.eq_false_iff.mpr hfalse]
      · simp [assign,hx,h.tie u e hx he]
    | z i =>
      by_cases hi : i = e
      · simp [assign,hi]
      · have hfalse : v (.z i) ≠ true := fun hz => hi ((sel i).mp (h.edge i hz))
        simp [assign,hi,Bool.eq_false_iff.mpr hfalse]
  · rintro ⟨e,b,rfl⟩
    exact assign_ok I e b

#print axioms Codes.Graph.formula_iff
#print axioms Codes.Graph.assign_ok
#print axioms Codes.Graph.models_iff
end Codes.Graph

