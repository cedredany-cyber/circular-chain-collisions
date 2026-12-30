/-
Concrete orders, nonempty intervals and support of signed return equations.
-/
import CodesForest
import CodesTotals

namespace Codes.Graph
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {U : Type} {n : ℕ} {I : Inc U n} {S : E n → Prop} {m : ℕ} {o : ℕ → Col U n}
    {p : Col U n → ℕ}

def Indexes (m : ℕ) (o : ℕ → Col U n) (p : Col U n → ℕ) :=
  ∀ c, p c < m ∧ o (p c) = c

lemma from_order (ho : Ordered m o) : ∃ p, Indexes m o p :=
  ⟨fun a => (ho a).choose,fun a => (ho a).choose_spec.1⟩

lemma index_inj (hp : Indexes m o p) : Function.Injective p := by
  intro x y he
  exact (hp x).2.symm.trans ((congrArg o he).trans (hp y).2)

lemma to_order [Fintype U] (hi : Function.Injective p) (hb : ∀ a, p a < Fintype.card (Col U n)) :
    ∃ o : ℕ → Col U n, Ordered (Fintype.card (Col U n)) o ∧
      Indexes (Fintype.card (Col U n)) o p := by
  let f (a : Col U n) : Fin (Fintype.card (Col U n)) := ⟨p a,hb a⟩
  have bij : Function.Bijective f := by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_,by simp⟩
    exact fun x y h => hi (congrArg Fin.val h)
  let e := Equiv.ofBijective f bij
  let order (i : ℕ) : Col U n := if h : i < Fintype.card (Col U n) then e.symm ⟨i,h⟩ else none
  have hx (a : Col U n) : order (p a) = a := by
    dsimp only [order];rw [dite_eq_left (hb a)]
    exact e.symm_apply_apply a
  refine ⟨order,?_,fun a => ⟨hb a,hx a⟩⟩
  intro a
  refine ⟨p a,⟨hb a,hx a⟩,?_⟩
  rintro i ⟨hi',he⟩
  dsimp only [order] at he
  rw [dite_eq_left hi'] at he
  have : (⟨i,hi'⟩ : Fin _) = e a := by rw [← he,e.apply_symm_apply]
  exact congrArg Fin.val this

lemma in_block (ho : Ordered m o) (hp : Indexes m o p) (l u : ℕ) (hu : u ≤ m) (a : Col U n) :
    restrict o l u a = true ↔ l ≤ p a ∧ p a < u := by
  have h := in_restrict ho hu l (hp a).1
  rwa [(hp a).2] at h

def Hit (I : Inc U n) (o : ℕ → Col U n) (m : ℕ) (e : E n) (b : Bool) :=
  ∃ l u, l < u ∧ u ≤ m ∧ BlockZero (formula I) view o m l u (word I e b)

theorem block_exact [Fintype U] (ho : Ordered m o) (e : E n) (b : Bool)
    (l u : ℕ) (hl : l < u) (hu : u ≤ m) :
    BlockZero (formula I) view o m l u (word I e b) ↔ restrict o l u = D I e := by
  have hs : ∃ a, restrict o l u a = true :=
    ⟨o l, (in_restrict ho hu l (lt_of_lt_of_le hl hu)).mpr ⟨le_rfl,hl⟩⟩
  rw [block_iff ho _ _ [] _ l u hu,return_exact I e b [] _ hs]

theorem hit_iff [Fintype U] (ho : Ordered m o) (hp : Indexes m o p) (e : E n) (b : Bool) :
    Hit I o m e b ↔ Consecutive p (D I e) := by
  classical
  constructor
  · rintro ⟨l,u,hl,hu,h⟩
    rw [← (block_exact ho e b l u hl hu).mp h]
    intro x y hx hy z hxz hzy
    apply (in_block ho hp l u hu z).mpr
    rw [in_block ho hp l u hu] at hx hy
    omega
  · intro hc
    let s := Finset.univ.filter fun a => D I e a = true
    have hs : s.Nonempty := ⟨priv e true,Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,(private_iff I e e true).mpr rfl⟩⟩
    obtain ⟨x,hx,hmin⟩ := Finset.exists_min_image s p hs
    obtain ⟨y,hy,hmax⟩ := Finset.exists_max_image s p hs
    have hu := (hp y).1
    have hl := hmin y hy
    refine ⟨p x,p y + 1,by omega,hu,?_⟩
    rw [block_exact ho e b _ _ (by omega) hu]
    funext z
    apply Bool.eq_iff_iff.mpr
    rw [in_block ho hp _ _ hu]
    have hi := index_inj hp
    have hx' : D I e x = true := (Finset.mem_filter.mp hx).2
    have hy' : D I e y = true := (Finset.mem_filter.mp hy).2
    constructor
    · rintro ⟨hlz,hzu⟩
      rcases hlz.eq_or_lt with he|hl'
      · rw [← hi he];exact hx'
      rcases (Nat.le_of_lt_succ hzu).eq_or_lt with he|hu'
      · rw [hi he];exact hy'
      exact hc _ _ hx' hy' _ hl' hu'
    · intro hz
      have hzs : z ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz⟩
      exact ⟨hmin z hzs,Nat.lt_succ_of_le (hmax z hzs)⟩

theorem patterns [Fintype U] (g : Simple I) (S : E n → Prop) :
    LinearForest I S ↔
      ∃ o : ℕ → Col U n, Ordered (Fintype.card (Col U n)) o ∧
        ∀ e b, Hit I o (Fintype.card (Col U n)) e b ↔ S e := by
  constructor
  · intro hf
    obtain ⟨p,hp,hb,hs⟩ := sufficient g hf
    obtain ⟨o,ho,hi⟩ := to_order hp hb
    exact ⟨o,ho,fun e b => (hit_iff ho hi e b).trans (hs e)⟩
  · rintro ⟨o,ho,hs⟩
    obtain ⟨p,hp⟩ := from_order ho
    have he : S = fun e => Consecutive p (D I e) :=
      funext fun e => propext (((hs e false).symm).trans (hit_iff ho hp e false))
    rw [he]
    exact necessary g p (index_inj hp)

#print axioms Codes.Graph.block_exact
#print axioms Codes.Graph.hit_iff
#print axioms Codes.Graph.patterns
end
end Codes.Graph

