/-
An explicit adverse order for any two distinct fibres of the Boolean construction.
Both words have adjacent opposite signs up to the final reference. On every pair
the first one begins positively. Their exact return answers differ.
-/
import CodesOrders

namespace Codes.Graph
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
abbrev Box (U : Type) (n : ℕ) := Cell (Var U n) (Idx U n)
variable {U : Type} {n : ℕ} {I : Inc U n} {e f : E n}

def underlying (I : Inc U n) (e : E n) (b : Bool) :=
  cellsOf (formula I) (assign I e b)

def stream (o : ℕ → Col U n) (w : GW U n) : SignedWalk.Word :=
  fun i => decide (w (o i) = 1)

lemma stream_ok (o : ℕ → Col U n) {w : GW U n} (hs : Signs w) (i : ℕ) :
    sign (stream o w i) = w (o i) := signed_of (hs _)

def priority (I : Inc U n) (e f : E n) (a : Box U n) : ℕ := by
  classical
  exact if D I e (T a) then 0 else
    if a = .bit (.z f) then 1 else if a = .guard then 2 else 3

def number (N : ℕ) (r : Box U n → ℕ) (first : Box U n → Bool) : Col U n → ℕ
| none => 2*N
| some (a,p) => 2*r a + if p = first a then 0 else 1

variable {N : ℕ} {r : Box U n → ℕ} {first : Box U n → Bool}

lemma num_bounded (hb : ∀ a, r a < N) (c : Col U n) : number N r first c < 2*N+1 := by
  rcases c with _|⟨a,p⟩
  · exact Nat.lt_succ_self _
  · have := hb a
    simp only [number];split <;> omega

lemma num_inj (hr : Function.Injective r) (hb : ∀ a, r a < N) :
    Function.Injective (number N r first) := by
  rintro (_|⟨a,p⟩) (_|⟨b,q⟩) he
  · rfl
  · have := hb b
    simp only [number] at he;split at he <;> omega
  · have := hb a
    simp only [number] at he;split at he <;> omega
  · simp only [number] at he
    have hab : a = b := hr (by split_ifs at he <;> omega)
    subst b
    have hpq : p = q := by
      cases p <;> cases q <;> cases h : first a <;> simp [h] at *
    rw [hpq]

lemma num_lt (N : ℕ) (first : Box U n → Bool) {a b : Box U n}
    (h : r a < r b) (p q : Bool) :
    number N r first (some (a,p)) < number N r first (some (b,q)) := by
  simp only [number]
  split_ifs <;> omega

lemma pairD (I : Inc U n) (e : E n) (a : Box U n) (p : Bool) :
    D I e (some (a,p)) = D I e (T a) := by
  cases p
  · exact (whole_pairs I e a).symm
  · rfl

lemma first_consecutive (hb : ∀ a, r a < N)
    (hk : ∀ x y, priority I e f x < priority I e f y → r x < r y) :
    Consecutive (number N r first) (D I e) := by
  classical
  intro x y _ hy z _ hzy
  rcases y with _|⟨b,q⟩
  · rw [no_ref] at hy;contradiction
  rcases z with _|⟨a,p⟩
  · have := hb b
    simp only [number] at hzy
    split at hzy <;> omega
  rw [pairD] at hy ⊢
  by_contra hn
  have ht : priority I e f b < priority I e f a := by
    simp only [priority,hy,hn,ite_true,ite_false]
    split_ifs <;> omega
  exact (num_lt N first (hk _ _ ht) q p).not_ge hzy.le

lemma second_gap (hne : e ≠ f)
    (hk : ∀ x y, priority I e f x < priority I e f y → r x < r y) :
    ¬Consecutive (number N r first) (D I f) := by
  classical
  have hleft := (private_iff I f f true).mpr rfl
  have hright := (private_slack I f f true).1.mpr rfl
  have hn : D I e (priv f true) ≠ true :=
    fun h => hne ((private_iff I e f true).mp h).symm
  have hn' : D I e (T (.light (.edge f))) ≠ true :=
    fun h => hne ((private_slack I e f true).1.mp h).symm
  have h1 : priority I e f (.bit (.z f)) < priority I e f .guard := by
    change D I e (T (.bit (.z f))) ≠ true at hn
    simp only [priority,hn,ite_true]
    simp [T,guard_gap]
  have h2 : priority I e f .guard < priority I e f (.light (.edge f)) := by
    simp only [priority,hn']
    simp [T,guard_gap]
  intro hc
  have g := hc _ _ hleft hright (T .guard)
    (num_lt N first (hk _ _ h1) true true) (num_lt N first (hk _ _ h2) true true)
  exact Bool.false_ne_true ((guard_gap I f true).symm.trans g)

lemma paired_order {o : ℕ → Col U n} (hi : Indexes (2*N+1) o (number N r first))
    (hr : Function.Injective r) (hb : ∀ a, r a < N)
    [Fintype U] (hn : N = Fintype.card (Box U n))
    (wf : first = underlying I e false) (f : E n) :
    SignedWalk.Paired (stream o (word I f false)) N ∧
      ∀ j, j ≤ N → stream o (word I e false) (2*j) = true := by
  let fn (a : Box U n) : Fin N := ⟨r a,hb a⟩
  have hsurj : Function.Bijective fn := by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_,by rw [Fintype.card_fin,hn]⟩
    exact fun _ _ he => hr (congrArg Fin.val he)
  have both (j : ℕ) (hj : j < N) :
      ∃ a : Box U n, o (2*j) = some (a,first a) ∧ o (2*j+1) = some (a,!(first a)) := by
    obtain ⟨a,ha⟩ := hsurj.2 (⟨j,hj⟩ : Fin N)
    have h : r a = j := congrArg Fin.val ha
    refine ⟨a,?_,?_⟩
    · simpa [number,h] using (hi (some (a,first a))).2
    · simpa [number,h] using (hi (some (a,!(first a)))).2
  constructor
  · intro j hj
    obtain ⟨a,he,ho⟩ := both j hj
    cases hs : first a <;> cases hv : cellsOf (formula I) (assign I f false) a <;>
      simp [stream,he,ho,word,pack,hs,hv,sign]
  · intro j hj
    rcases hj.eq_or_lt with he|hl
    · subst j
      have h : o (2*N) = none := (hi none).2
      simp [stream,h,word,pack]
    · obtain ⟨a,he,_⟩ := both j hl
      rw [wf] at he
      cases hv : cellsOf (formula I) (assign I e false) a <;>
        simp [stream,he,underlying,word,pack,hv,sign]

theorem adverse [Fintype U] (I : Inc U n) (e f : E n) (hne : e ≠ f) :
    let k := Fintype.card (Box U n)
    ∃ o : ℕ → Col U n, Ordered (2*k+1) o ∧
      Hit I o (2*k+1) e false ∧ ¬Hit I o (2*k+1) f false ∧
      SignedWalk.Paired (stream o (word I e false)) k ∧
      SignedWalk.Paired (stream o (word I f false)) k ∧
      (∀ j, j ≤ k → stream o (word I e false) (2*j) = true) ∧ o (2*k) = none := by
  classical
  dsimp only
  let k := Fintype.card (Box U n)
  have le : Fintype.card (Col U n) = 2*k+1 := by
    simp [Col,Label,k,Box,Nat.mul_comm]
  obtain ⟨r,hr,hb,hk⟩ := refine_order (priority I e f)
  let first := underlying I e false
  have hh : ∀ a, number k r first a < Fintype.card (Col U n) :=
    fun a => by rw [le]; exact num_bounded hb a
  obtain ⟨o,ho,hi⟩ := to_order (num_inj hr hb) hh
  rw [le] at ho hi
  have pe := paired_order hi hr hb rfl (show first = underlying I e false from rfl) e
  have pf := paired_order hi hr hb rfl (show first = underlying I e false from rfl) f
  refine ⟨o,ho,?_,?_,pe.1,pf.1,pe.2,(hi none).2⟩
  · exact (hit_iff ho hi e false).mpr (first_consecutive hb hk)
  · exact fun h => second_gap hne hk ((hit_iff ho hi f false).mp h)

#print axioms Codes.Graph.adverse
#print axioms Codes.Graph.stream_ok
end
end Codes.Graph

