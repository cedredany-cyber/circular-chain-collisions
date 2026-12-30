/-
Register accounting for the coefficient table. Labels are supplied names.
A name comparison and a bounded-field inspection are register operations.
A graph incidence is one direct access. Input lists and order are explicit.
-/
import ProdCostCode
namespace SignedWalk.Circle.Radix.Size.ProdCost
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {V C W : Type}

abbrev Job (V C : Type) := List (Bool × Codes.Label V C)

/-- Retain all multiplicities, including the two copies of the reference. -/
def terms (φ : C → Codes.Clause V) : Codes.Row V C → Job V C
  | .pair a => [(true,Codes.T a),(true,Codes.F a)]
  | .lock => [(true,Codes.T .guard),(false,none)]
  | .clause j =>
    let d := φ j
    [(true,Codes.step d.1),(true,Codes.step d.2.1),(true,Codes.step d.2.2),
      (true,Codes.T (.light j)),(true,Codes.T (.heavy j)),(true,Codes.T (.heavy j)),
      (false,none),(false,none)]

def outputTerms (view : W → V) (w : W) : Job V C :=
  [(true,Codes.T (.bit (view w))),(true,none)]

structure Entry where
  value : ℤ
  log : List (ℤ × ℤ)
deriving Repr, DecidableEq

/-- Each log pair holds the previous accumulator and the signed indicator
being added. Each entry in the log uses one comparison and one addition. -/
def eval (same : Codes.Label V C → Codes.Label V C → Bool) (x : Codes.Label V C) :
    Job V C → Entry
  | [] => ⟨0,[]⟩
  | (b,y)::l =>
    let z := eval same x l
    let d := if same x y then Codes.sign b else 0
    ⟨z.value + d,(z.value,d)::z.log⟩

def Entry.Bounded (z : Entry) (k : ℕ) :=
  |z.value| ≤ (k:ℤ) ∧ ∀ t ∈ z.log,
    |t.1| ≤ (k:ℤ) ∧ |t.2| ≤ 1 ∧ |t.1+t.2| ≤ (k:ℤ)

lemma Entry.Bounded.mono {z : Entry} {j k : ℕ} (h : z.Bounded j) (e : j ≤ k) :
    z.Bounded k := by
  have he : (j:ℤ) ≤ k := by exact_mod_cast e
  refine ⟨h.1.trans he,?_⟩
  intro t ht
  obtain ⟨a,b,c⟩ := h.2 t ht
  exact ⟨a.trans he,b,c.trans he⟩

theorem eval_budget (same : Codes.Label V C → Codes.Label V C → Bool)
    (x : Codes.Label V C) (l : Job V C) :
    (eval same x l).log.length = l.length ∧ (eval same x l).Bounded l.length := by
  induction l with
  | nil => simp [eval,Entry.Bounded]
  | cons a l ih =>
    rcases a with ⟨b,y⟩
    let d := if same x y then Codes.sign b else 0
    have hd : |d| ≤ 1 := by unfold d; cases b <;> cases same x y <;> decide
    have hv : |(eval same x l).value + d| ≤ ((l.length+1:ℕ):ℤ) := by
      rw [Nat.cast_add,Nat.cast_one]
      exact (abs_add_le _ _).trans (add_le_add ih.2.1 hd)
    have hm := ih.2.mono (Nat.le_succ l.length)
    rw [eval,List.length_cons]
    refine ⟨congrArg Nat.succ ih.1,hv,?_⟩
    intro t ht
    rcases List.mem_cons.mp ht with rfl|ht
    · exact ⟨hm.1,hd,hv⟩
    · exact hm.2 t ht

noncomputable def equalName (x y : Codes.Label V C) : Bool := by
  classical
  exact decide (x=y)

lemma indicator (x y : Codes.Label V C) (b : Bool) :
    (if equalName x y then Codes.sign b else (0:ℤ)) =
    Codes.sign b * Codes.delta x y := by
  classical
  by_cases h : x = y <;> simp [equalName,Codes.delta,h]

theorem eval_col (φ : C → Codes.Clause V) (o : ℕ → Codes.Label V C)
    (r : Codes.Row V C) (i : ℕ) :
    (eval equalName (o i) (terms φ r)).value = Codes.col φ o r i := by
  cases r <;> simp only [terms,eval,indicator,Codes.col,Codes.row] <;>
    norm_num [Codes.sign] <;> ring

theorem eval_out (view : W → V) (o : ℕ → Codes.Label V C) (w : W) (i : ℕ) :
    (eval equalName (o i) (outputTerms view w)).value = Codes.outCol view o w i := by
  simp only [outputTerms,eval,indicator,Codes.outCol,Codes.output]
  norm_num [Codes.sign]
  ring

section Incidence
open Codes.Graph
variable {U : Type} {n : ℕ}

/-- An incidence request depends on the formula index alone. -/
def request : Idx U n → Option (U × Codes.Graph.E n)
  | .right (some u) i | .both (some u) i | .fwd u i | .rev u i => some (u,i)
  | _ => none

def lookup (I : Inc U n) : Option (U × Codes.Graph.E n) → Bool × ℕ
  | none => (false,0)
  | some (u,i) => (I u i,1)

/-- The formula decoder sees only the one bit returned by lookup. -/
def decode (j : Idx U n) (answer : Bool) :=
  formula (fun _ _ => answer) j

def query (I : Inc U n) (j : Idx U n) :=
  let r := lookup I (request j)
  (decode j r.1,r.2)

theorem one_read (I : Inc U n) (j : Idx U n) :
    (query I j).1 = formula I j ∧ (query I j).2 ≤ 1 := by
  constructor
  · cases j with
    | right a i | both a i => cases a <;> rfl
    | _ => rfl
  · unfold query
    rcases request j with _|⟨u,i⟩ <;> simp [lookup]

theorem graph_terms (I : Inc U n) (r : Codes.Row (Var U n) (Idx U n)) :
    terms (fun j => (query I j).1) r = terms (formula I) r := by
  rw [show (fun j => (query I j).1) = formula I from funext (fun j => (one_read I j).1)]

end Incidence

variable (A : Code V C W)
noncomputable def jobs : List (Job V C) :=
  A.cs.map (terms A.φ) ++ A.vs.map (outputTerms A.out)

noncomputable def entries (i : ℕ) := (jobs A).map (eval equalName (A.order i))

lemma jobs_length : (jobs A).length = Jn A := by
  simp [jobs,Jn,Code.core,Code.aux]

lemma short_job (l : Job V C) (h : l ∈ jobs A) : l.length ≤ 8 := by
  rcases List.mem_append.mp h with hr|hv
  · obtain ⟨r,_,rfl⟩ := List.mem_map.mp hr
    cases r <;> simp [terms]
  · obtain ⟨w,_,rfl⟩ := List.mem_map.mp hv
    exact (by decide : 2 ≤ 8)

theorem entry_bound (i : ℕ) (e : Entry) (he : e ∈ entries A i) :
    e.log.length ≤ 8 ∧ e.Bounded 8 := by
  obtain ⟨l,h,rfl⟩ := List.mem_map.mp he
  have t := eval_budget equalName (A.order i) l
  exact ⟨t.1.le.trans (short_job A l h),t.2.mono (short_job A l h)⟩

theorem table_correct (i : ℕ) :
    (entries A i).map Entry.value = (A.core++A.aux).map (valAt i) := by
  simp only [entries,jobs,Code.core,Code.aux,List.map_append,List.map_map]
  apply congrArg₂ List.append
  · apply congrArg (fun f => A.cs.map f)
    funext r
    exact eval_col A.φ A.order r i
  · apply congrArg (fun f => A.vs.map f)
    funext w
    exact eval_out A.out A.order w i

theorem table_run (p i : ℕ) :
    column (1000000*(A.m+1)) (Dstar A) p ((entries A i).map Entry.value) = run A p i := by
  rw [table_correct,run]

/-- Register convention. Reserve sixteen slots per entry for row decoding,
the possible incidence lookup, loading the column label and output. Each term
reserves six slots for name and sign fields, equality, selection, addition
and movement. Each log record has one comparison and one addition. -/
def Entry.cost (z : Entry) := 16+6*z.log.length

noncomputable def tableCost :=
  ((List.range A.m).map (fun i => ((entries A i).map Entry.cost).sum)).sum

noncomputable def termCount :=
  ((List.range A.m).map (fun i => ((entries A i).map (fun z => z.log.length)).sum)).sum

lemma charge_sum {α : Type} (l : List α) (f : α → ℕ) {b : ℕ}
    (h : ∀ a ∈ l, f a ≤ b) : (l.map f).sum ≤ b*l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ,add_comm]
    exact Nat.add_le_add (ih (fun t ht => h t (by simp [ht]))) (h a (by simp))

lemma table_charge (f : Entry → ℕ) {b : ℕ}
    (h : ∀ i, ∀ e ∈ entries A i, f e ≤ b) :
    ((List.range A.m).map (fun i => ((entries A i).map f).sum)).sum ≤ b*A.m*Jn A := by
  have hh (i : ℕ) : ((entries A i).map f).sum ≤ b * Jn A := by
    simpa only [entries,List.length_map,jobs_length] using charge_sum (entries A i) f (h i)
  have he := charge_sum (List.range A.m) (fun i => ((entries A i).map f).sum)
    (b:=b*Jn A) (fun i _ => hh i)
  rw [List.length_range, mul_right_comm b] at he
  exact he

theorem term_bound : termCount A ≤ 8*A.m*Jn A :=
  table_charge A (fun e => e.log.length) (fun i e h => (entry_bound A i e h).1)

theorem table_bound : tableCost A ≤ 64*A.m*Jn A := by
  apply table_charge A Entry.cost
  intro i e h
  have he := (entry_bound A i e h).1
  unfold Entry.cost
  omega

#print axioms eval_budget
#print axioms eval_col
#print axioms eval_out
#print axioms one_read
#print axioms graph_terms
#print axioms entry_bound
#print axioms table_correct
#print axioms table_run
#print axioms term_bound
#print axioms table_bound

/-- Executable table front end, with an explicit name comparison. -/
def prepare (same : Codes.Label V C → Codes.Label V C → Bool)
    (φ : C → Codes.Clause V) (view : W → V) (cs : List (Codes.Row V C)) (vs : List W)
    (x : Codes.Label V C) : List Entry :=
  (cs.map (terms φ) ++ vs.map (outputTerms view)).map (eval same x)

theorem prepare_exact (same : Codes.Label V C → Codes.Label V C → Bool)
    (hs : ∀ x y, same x y = true ↔ x = y) (i : ℕ) :
    prepare same A.φ A.out A.cs A.vs (A.order i) = entries A i := by
  have he : same = equalName := by
    funext x y
    apply Bool.eq_iff_iff.mpr
    simp [hs,equalName]
  rw [he]
  rfl

section GraphExecution
open Codes.Graph
variable {U : Type} {n : ℕ}

def makeColumn (D T p : ℕ) (I : Inc U n) (same : Col U n → Col U n → Bool)
    (cs : List (Codes.Row (Var U n) (Idx U n))) (vs : List (Visible U n)) (x : Col U n) :=
  let columnEntries := prepare same (fun j => (query I j).1) Codes.Graph.view cs vs x
  column D T p (columnEntries.map Entry.value)

theorem makeColumn_correct (G : Code (Var U n) (Idx U n) (Visible U n)) (I : Inc U n)
    (hf : G.φ = formula I) (hv : G.out = Codes.Graph.view)
    (same : Col U n → Col U n → Bool) (hs : ∀ x y, same x y = true ↔ x = y) (p i : ℕ) :
    makeColumn (1000000*(G.m+1)) (Dstar G) p I same G.cs G.vs (G.order i) =
      run G p i := by
  unfold makeColumn
  rw [show (fun j => (query I j).1) = formula I from funext (fun j => (one_read I j).1),
    ← hf, ← hv, prepare_exact G same hs, table_run]
end GraphExecution

#print axioms prepare_exact
#print axioms makeColumn_correct
end SignedWalk.Circle.Radix.Size.ProdCost

