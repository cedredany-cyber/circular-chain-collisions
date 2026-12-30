/-
Daniel Kanaan, 2026. Boolean coding of the signed rows for the collision construction.
Lean development prepared with OpenAI ChatGPT and Codex.
No hypotheses about geometric realizability enter the Boolean part.
-/
import Circle
import Mathlib.Tactic.DeriveFintype
import Mathlib.Data.Fintype.Card

namespace Codes
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable {V C W : Type}

abbrev Lit (V : Type) := V × Bool
abbrev Clause (V : Type) := Lit V × Lit V × Lit V
def pos (i : V) : Lit V := (i,true)
def neg (i : V) : Lit V := (i,false)

inductive Cell (V C : Type) where
| bit : V → Cell V C
| guard : Cell V C
| light : C → Cell V C
| heavy : C → Cell V C
deriving Fintype
abbrev Label (V C : Type) := Option (Cell V C × Bool)
abbrev Word (V C : Type) := Label V C → ℤ

def realLit (v : V → Bool) (x : Lit V) : Bool := if x.2 then v x.1 else !(v x.1)
def valid (v : V → Bool) (d : Clause V) : Bool :=
  realLit v d.1 || realLit v d.2.1 || realLit v d.2.2
def Model (φ : C → Clause V) (v : V → Bool) : Prop := ∀ j, valid v (φ j) = true

/-- Two slack bits, computed even on invalid clauses. -/
def sl (a b c : Bool) : Bool × Bool :=
  (xor a (xor b c), !(a && b && c))

def value (φ : C → Clause V) (v : V → Bool) (j : C) : Bool × Bool :=
  let d := φ j
  sl (realLit v d.1) (realLit v d.2.1) (realLit v d.2.2)

def cellsOf (φ : C → Clause V) (v : V → Bool) : Cell V C → Bool
| .bit i => v i
| .guard => true
| .light j => (value φ v j).1
| .heavy j => (value φ v j).2

def sign (x : Bool) : ℤ := if x then 1 else -1
def pack (φ : C → Clause V) (v : V → Bool) : Word V C
| none => 1
| some (a,p) => if p then sign (cellsOf φ v a) else -sign (cellsOf φ v a)

def Signs (w : Word V C) := ∀ a, w a = 1 ∨ w a = -1
def Normal (w : Word V C) := Signs w ∧ w none = 1
def T (i : Cell V C) : Label V C := some (i,true)
def F (i : Cell V C) : Label V C := some (i,false)
def step (l : Lit V) : Label V C := some (.bit l.1,l.2)

inductive Row (V C : Type) where
| pair : Cell V C → Row V C
| lock : Row V C
| clause : C → Row V C
deriving Fintype

def row (φ : C → Clause V) (w : Word V C) : Row V C → ℤ
| .pair i => w (T i) + w (F i)
| .lock => w (T .guard) - w none
| .clause j =>
  let d := φ j
  w (step d.1) + w (step d.2.1) + w (step d.2.2)
      + w (T (.light j)) + 2 * w (T (.heavy j)) - 2 * w none

def Checks (φ : C → Clause V) (w : Word V C) := ∀ j, row φ w j = 0

def output (view : W → V) (w : Word V C) (i : W) := w (T (.bit (view i))) + w none
def total (cells : List (Cell V C)) (w : Word V C) : ℤ :=
  w none + (cells.map fun i => w (T i) + w (F i)).sum

lemma total_ref {φ : C → Clause V} {w : Word V C} (h : Checks φ w) (cells : List (Cell V C)) :
    total cells w = w none := by
  induction cells with
  | nil => simp [total]
  | cons i l ih =>
    have hi : w (T i) + w (F i) = 0 := h (.pair i)
    simpa [total,hi] using ih

lemma sign_inj : Function.Injective sign := by decide
lemma sign_yes (b : Bool) : sign b = 1 ↔ b = true := by cases b <;> decide
lemma signed_of {a : ℤ} (h : a = 1 ∨ a = -1) : sign (decide (a = 1)) = a := by
  rcases h with rfl | rfl <;> decide

/-- A clause is encoded faithfully, including the case of repeated literals. -/
theorem slack (a b c u t : Bool) :
    sign a + sign b + sign c + sign u + 2*sign t - 2*1 = 0 ↔
      (a || b || c) = true ∧ (u,t) = sl a b c := by
  cases a <;> cases b <;> cases c <;> cases u <;> cases t <;> decide

lemma signed_pack (φ : C → Clause V) (v : V → Bool) : Normal (pack φ v) := by
  refine ⟨?_,rfl⟩
  rintro (_|⟨a,p⟩)
  · exact .inl rfl
  · cases p <;> cases h : cellsOf φ v a <;> simp [pack,h,sign]

lemma step_pack (φ : C → Clause V) (v : V → Bool) (l : Lit V) :
    pack φ v (step l) = sign (realLit v l) := by
  rcases l with ⟨i,p⟩
  cases p <;> cases h : v i <;> simp [step,pack,cellsOf,realLit,h,sign]

theorem check_pack {φ : C → Clause V} {v : V → Bool} (h : Model φ v) : Checks φ (pack φ v) := by
  rintro (a|_|j)
  · simp [row,pack,T,F]
  · rfl
  · unfold row
    dsimp only
    rw [step_pack,step_pack,step_pack]
    apply (slack _ _ _ (value φ v j).1 (value φ v j).2).2
    exact ⟨h j,rfl⟩

def unpack (w : Word V C) (i : V) : Bool := decide (w (T (.bit i)) = 1)

lemma unpack_pack (φ : C → Clause V) (v : V → Bool) : unpack (pack φ v) = v := by
  funext i
  cases h : v i <;> simp [unpack,pack,T,cellsOf,h,sign]

lemma raw_lit {φ : C → Clause V} {w : Word V C} (hn : Normal w) (hc : Checks φ w)
    (l : Lit V) : w (step l) = sign (realLit (unpack w) l) := by
  rcases l with ⟨i,p⟩
  have b : w (T (.bit i)) + w (F (.bit i)) = 0 := hc (.pair (.bit i))
  have a : sign (unpack w i) = w (T (.bit i)) := signed_of (hn.1 _)
  have ss (t : Bool) : sign (!t) = -sign t := by cases t <;> decide
  cases p
  · change w (F (.bit i)) = sign (!(unpack w i))
    rw [ss,a]; omega
  · exact a.symm

theorem cert_iff (φ : C → Clause V) (w : Word V C) :
    Normal w ∧ Checks φ w ↔ ∃ v, Model φ v ∧ w = pack φ v := by
  constructor
  · rintro ⟨hn,hc⟩
    let bits (a : Cell V C) := decide (w (T a) = 1)
    have hbits (a : Cell V C) : sign (bits a) = w (T a) := signed_of (hn.1 _)
    have hj (j : C) : valid (unpack w) (φ j) = true ∧
        (bits (.light j), bits (.heavy j)) = value φ (unpack w) j := by
      have ha := hc (.clause j)
      simp only [row,raw_lit hn hc,hn.2,← hbits] at ha
      exact (slack _ _ _ _ _).1 ha
    refine ⟨unpack w,fun j => (hj j).1,?_⟩
    have hh (i : Cell V C) : w (T i) = sign (cellsOf φ (unpack w) i) := by
      rw [← hbits]
      congr 1
      cases i with
      | bit i => rfl
      | guard =>
        have hg : w (T .guard) - w none = 0 := hc .lock
        exact (sign_yes _).1 ((hbits _).trans (sub_eq_zero.mp hg |>.trans hn.2))
      | light j => exact congrArg Prod.fst (hj j).2
      | heavy j => exact congrArg Prod.snd (hj j).2
    funext l
    rcases l with _|⟨a,p⟩
    · exact hn.2
    cases p
    · have h : w (T a) + w (F a) = 0 := hc (.pair a)
      change w (F a) = -sign (cellsOf φ (unpack w) a)
      rw [← hh]
      omega
    · exact hh a
  · rintro ⟨v,hv,rfl⟩
    exact ⟨signed_pack _ _,check_pack hv⟩

/-- A proof of the row norm bound that includes repetitions and zeroed terms. -/
theorem row_bound (φ : C → Clause V) {w : Word V C} (h : ∀ a, -1 ≤ w a ∧ w a ≤ 1) (r : Row V C) :
    -8 ≤ row φ w r ∧ row φ w r ≤ 8 := by
  cases r with
  | pair a => simp only [row]; have := h (T a); have := h (F a); omega
  | lock => simp only [row]; have := h (T .guard); have := h none; omega
  | clause j =>
    simp only [row]
    have := h (step (φ j).1)
    have := h (step (φ j).2.1)
    have := h (step (φ j).2.2)
    have := h (T (.light j))
    have := h (T (.heavy j))
    have := h none
    omega

def mask (w : Word V C) (s : Label V C → Bool) : Word V C := fun a => if s a then w a else 0
def flip (w : Word V C) (s : Label V C → Bool) : Word V C := fun a => w a - 2*mask w s a
def diff (w v : Word V C) : Label V C → Bool := fun a => decide (w a ≠ v a)

def Returns (φ : C → Clause V) (view : W → V) (cells : List (Cell V C)) (w : Word V C)
    (s : Label V C → Bool) : Prop :=
  Checks φ (mask w s) ∧ (∀ i, output view (mask w s) i = 0) ∧ total cells (mask w s) = 0

lemma flip_signs {w : Word V C} (h : Signs w) (s : Label V C → Bool) : Signs (flip w s) := by
  intro l
  have := h l
  unfold flip mask
  split <;> omega

lemma diff_flip {w : Word V C} (h : Signs w) (s : Label V C → Bool) : diff w (flip w s) = s := by
  funext l
  rcases h l with ha|ha <;> cases hs : s l <;> simp [diff,flip,mask,hs,ha]

lemma flip_diff {w v : Word V C} (h : Signs w) (k : Signs v) : flip w (diff w v) = v := by
  funext l
  rcases h l with ha|ha <;> rcases k l with hb|hb <;> simp [diff,flip,mask,ha,hb]

lemma flip_row (φ : C → Clause V) (w : Word V C) (s : Label V C → Bool) (j : Row V C) :
    row φ (flip w s) j = row φ w j - 2*row φ (mask w s) j := by
  cases j <;> simp only [row,flip] <;> omega

lemma flip_output (view : W → V) (w : Word V C) (s : Label V C → Bool) (j : W) :
    output view (flip w s) j = output view w j - 2*output view (mask w s) j := by
  simp only [output,flip]; omega

/-- Pair constraints identify the total with the reference, so restricted zero
    sum is precisely preservation of normalization. No completeness assumption
    on the auxiliary list is needed, even for this implication. -/
theorem returns_iff {φ : C → Clause V} {view : W → V} {cells : List (Cell V C)}
    {w : Word V C} (h : Normal w) (hc : Checks φ w) (s : Label V C → Bool) :
    Returns φ view cells w s ↔
      (Normal (flip w s) ∧ Checks φ (flip w s)) ∧ output view (flip w s) = output view w := by
  constructor
  · rintro ⟨hm,ho,ht⟩
    rw [total_ref hm] at ht
    refine ⟨⟨⟨flip_signs h.1 s,?_⟩,?_⟩,?_⟩
    · simp [flip,h.2,ht]
    · intro j
      rw [flip_row,hc,hm];omega
    · funext i
      rw [flip_output,ho];omega
  · rintro ⟨⟨ha,hb⟩,ho⟩
    have hm : Checks φ (mask w s) := by
      intro j
      have := hb j
      rw [flip_row,hc] at this;omega
    refine ⟨hm,?_,?_⟩
    · intro i
      have := congrFun ho i
      rw [flip_output] at this;omega
    · rw [total_ref hm]
      have := ha.2
      simp only [flip,h.2] at this
      omega

lemma output_iff (φ : C → Clause V) (view : W → V) (v v' : V → Bool) :
    output view (pack φ v) = output view (pack φ v') ↔ ∀ i, v (view i) = v' (view i) := by
  constructor
  · intro h i
    exact sign_inj (add_right_cancel (congrFun h i))
  · intro h
    funext i
    simp [output,T,pack,cellsOf,h]

/-- Every solution, even without the choice of a global sign, reduces to one
    of the two presentations of a normalized word. -/
theorem orient_iff {φ : C → Clause V} {w : Word V C} (hs : Signs w) :
    Checks φ w ↔ ∃ v, Model φ v ∧ (w = pack φ v ∨ w = fun a => -pack φ v a) := by
  have flipneg (x : Word V C) (hc : Checks φ x) : Checks φ (fun i => -x i) := by
    intro j
    have := hc j
    cases j <;> simp only [row] at * <;> omega
  constructor
  · intro hc
    rcases hs none with hp|hn
    · obtain ⟨v,hv,he⟩ := (cert_iff _ _).1 ⟨⟨hs,hp⟩,hc⟩
      exact ⟨v,hv,.inl he⟩
    · have hnorm : Normal (fun a => -w a) := by
        refine ⟨fun i => ?_,by change -w none = 1; omega⟩
        have := hs i
        change -w i = 1 ∨ -w i = -1
        omega
      obtain ⟨v,hv,he⟩ := (cert_iff _ _).1 ⟨hnorm,flipneg w hc⟩
      refine ⟨v,hv,.inr ?_⟩
      funext a
      have h := congrFun he a
      change -w a = pack φ v a at h
      change w a = -pack φ v a
      omega
  · rintro ⟨v,hv,rfl|rfl⟩
    · exact check_pack hv
    · exact flipneg _ (check_pack hv)

#print axioms Codes.cert_iff
#print axioms Codes.row_bound
#print axioms Codes.total_ref
#print axioms Codes.returns_iff
#print axioms Codes.orient_iff
end Codes

