module

/-
Exact minimax threshold for the pure planar equal-turn chain, with labels
and arbitrary translated frames. No assumption on the decoding function.
-/
public import Circle

@[expose] public section
namespace SignedWalk.Circle
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

def constant (z : State) := spins z (fun _ => z)
def plain (z : State) (v : Plane) := view z (fun _ => z) v
def answer (z : State) (s : Word) (a b : ℕ) :=
  decide (walk (constant z) s a = walk (constant z) s b)

def Possible (z : State) (m : ℕ) (e : ℝ) : Prop :=
  ∃ read : (ℕ → Plane) → ℕ → ℕ → Bool,
    ∀ (v : Plane) (s : Word) (W : ℕ → Plane),
      Noise (plain z v) s W m e → ∀ i j, i ≤ m → j ≤ m → read W i j = answer z s i j

theorem sufficient (z : State) (m : ℕ) (e : ℝ) (small : 2*e < |z.val.2|) :
    Possible z m e := by
  refine ⟨detect (constant z) ambient, ?_⟩
  intro v s W noise a b ha hb
  have gap (i : ℕ) (_ : i+1 < m) :
      (constant z).budget i + (constant z).budget (i+1) + 2*e < (constant z).radius := by
    change ds z z + ds z z + 2*e < |z.val.2|
    have h : ds z z = 0 := arc.self z
    rwa [h,zero_add,zero_add]
  have ok := collision noise gap ha hb
  have inj := (plain z v).inj (walk (constant z) s a) (walk (constant z) s b)
  have conv : (plain z v).f (walk (constant z) s a) = (plain z v).f (walk (constant z) s b)
      ↔ walk (constant z) s a = walk (constant z) s b := ⟨inj,congrArg _⟩
  exact Bool.eq_iff_iff.mpr (by unfold answer; rw [decide_eq_true_eq]; exact ok.trans conv)

def plus : Word := fun _ => true
def changeLast (n : ℕ) : Word := fun i => decide (i ≠ n+1)

lemma same (z : State) (n i : ℕ) (h : i ≤ n+1) :
    walk (constant z) (changeLast n) i = walk (constant z) plus i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [walk,walk,ih (by omega)]
    have hi : changeLast n i = plus i := by
      unfold changeLast plus
      exact decide_eq_true (by omega)
    rw [hi]

lemma returns (z : State) (n : ℕ) :
    walk (constant z) (changeLast n) (n+2) = walk (constant z) plus n := by
  rw [walk,same z n (n+1) (le_refl _),walk]
  have last : changeLast n (n+1) = false := by simp [changeLast]
  rw [last]
  exact inverse _ _

lemma escapes (z : State) (n : ℕ) :
    ds (walk (constant z) plus n) (walk (constant z) plus (n+2)) = 2*|z.val.2| := by
  have hh (i : ℕ) : walk (constant z) plus (i+1) = act z (walk (constant z) plus i) := by rw [walk]; rfl
  rw [hh (n+1),hh n]
  exact pair _ _

def displacement (x y : Plane) : Plane := ((x.1-y.1)/2,(x.2-y.2)/2)

lemma advance (a x y : Plane) :
    d (shift (0,0) a) (shift (displacement x y) a) = d x y / 2 := by
  apply deq _ _ _ (div_nonneg (pos x y) (by norm_num))
  rw [div_pow,square]
  dsimp [shift,displacement]
  ring

lemma retreat (x y : Plane) :
    d (shift (0,0) x) (shift (displacement x y) y) = d x y / 2 := by
  apply deq _ _ _ (div_nonneg (pos x y) (by norm_num))
  rw [div_pow,square]
  dsimp [shift,displacement]
  ring

theorem impossible (z : State) (n : ℕ) (e : ℝ)
    (positive : 0 < |z.val.2|) (large : |z.val.2| ≤ 2*e) : ¬Possible z (n+2) e := by
  let P := walk (constant z) plus
  let T := walk (constant z) (changeLast n)
  let x := (P (n+2)).val
  let y := (T (n+2)).val
  let v := displacement x y
  let U := fun i => shift (0,0) (P i).val
  let V := fun i => shift v (T i).val
  have dsxy : d x y = 2*|z.val.2| := by
    unfold x y T
    rw [returns,symm]
    exact escapes z n
  have close (i : ℕ) (hi : i ≤ n+2) : d (U i) (V i) ≤ 2*e := by
    have hh : d (U i) (V i) = d x y / 2 := by
      by_cases last : i = n+2
      · subst i
        exact retreat x y
      · unfold U V T
        rw [same z n i (by omega)]
        exact advance (P i).val x y
    linarith
  let W := fun i => mid (U i) (V i)
  have noise₁ : Noise (plain z (0,0)) plus W (n+2) e :=
    fun i hi => (half (U i) (V i) e (close i hi)).1
  have noise₂ : Noise (plain z v) (changeLast n) W (n+2) e :=
    fun i hi => (half (U i) (V i) e (close i hi)).2
  have nt : answer z plus n (n+2) = false := by
    apply decide_eq_false
    intro he
    have eq := escapes z n
    rw [← he] at eq
    have zero : ds (P n) (P n) = 0 := arc.self _
    unfold P at zero
    linarith
  have yes : answer z (changeLast n) n (n+2) = true := by
    apply decide_eq_true
    rw [returns,same z n n (by omega)]
  rintro ⟨read,ok⟩
  have h₁ := ok _ _ _ noise₁ n (n+2) (by omega) (by omega)
  have h₂ := ok _ _ _ noise₂ n (n+2) (by omega) (by omega)
  rw [nt] at h₁
  rw [yes,h₁] at h₂
  contradiction

theorem exact_threshold (z : State) (n : ℕ) (e : ℝ)
    (positive : 0 < |z.val.2|) :
    Possible z (n+2) e ↔ e < |z.val.2|/2 := by
  constructor
  · intro h
    by_contra hn
    exact impossible z n e positive (by linarith) h
  · exact fun h => sufficient z _ _ (by linarith)

end
end SignedWalk.Circle
