/-
Combining the exact interval pattern with the physical return theorem.
Uses Fibre.lean in addition to the complete Codes family.
-/
import CodesAdverse
import Fibre

namespace Codes
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
lemma neg_returns {V C W : Type} (φ : C → Clause V) (view : W → V)
    (w : Word V C) (s : Label V C → Bool) :
    Returns φ view [] (fun a => -w a) s ↔ Returns φ view [] w s := by
  have hn (a : Label V C) : mask (fun a => -w a) s a = -mask w s a := by
    cases h : s a <;> simp [mask,h]
  have hr (j : Row V C) : row φ (mask (fun a => -w a) s) j = -row φ (mask w s) j := by
    cases j <;> simp only [row,hn] <;> omega
  have hv (j : W) : output view (mask (fun a => -w a) s) j = -output view (mask w s) j := by
    simp only [output,hn];omega
  simp only [Returns,Checks,hr,hv,neg_eq_zero,total,List.map_nil,List.sum_nil,add_zero,hn]

namespace Graph
open SignedWalk.Circle.Radix
variable {U : Type} [Fintype U] {n m : ℕ} {I : Inc U n} {o : ℕ → Col U n}
def setup (I : Inc U n) (ho : Ordered m o) := Code.make (formula I) view o ho
def occurs (I : Inc U n) (ho : Ordered m o) {q : ℝ} (h : (setup I ho).Admissible q)
    (x : SignedWalk.Word) :=
  ∃ l u, l < u ∧ u ≤ m ∧ SignedWalk.walk ((setup I ho).book q h).model x l =
    SignedWalk.walk ((setup I ho).book q h).model x u

theorem actual_hit (ho : Ordered m o) {q : ℝ} (h : (setup I ho).Admissible q)
    (e : E n) (b : Bool) (x : SignedWalk.Word)
    (fit : (setup I ho).agrees x (word I e b) ∨ (setup I ho).agrees x (fun a => -word I e b a)) :
    occurs I ho h x ↔ Hit I o m e b := by
  have each (l u : ℕ) (hl : l < u) (hu : u ≤ m) :
      SignedWalk.walk ((setup I ho).book q h).model x l =
        SignedWalk.walk ((setup I ho).book q h).model x u ↔
      BlockZero (formula I) view o m l u (word I e b) := by
    rw [block_iff ho _ _ [] _ l u hu]
    rcases fit with ha|ha
    · exact (setup I ho).physical_return h ha hl.le hu
    · exact ((setup I ho).physical_return h ha hl.le hu).trans
        (neg_returns (formula I) view _ _)
  exact ⟨fun ⟨l,u,hl,hu,he⟩ => ⟨l,u,hl,hu,(each l u hl hu).mp he⟩,
         fun ⟨l,u,hl,hu,he⟩ => ⟨l,u,hl,hu,(each l u hl hu).mpr he⟩⟩

theorem rotations_iff (g : Simple I) (S : E n → Prop) :
    LinearForest I S ↔
    ∃ (o : ℕ → Col U n) (ho : Ordered (Fintype.card (Col U n)) o)
      (q : ℚ) (h : (setup I ho).Admissible q),
      ∀ e b, occurs I ho h (stream o (word I e b)) ↔ S e := by
  rw [patterns g S]
  have equiv {p : ℕ → Col U n} (hp : Ordered (Fintype.card (Col U n)) p)
      {q : ℝ} (h : (setup I hp).Admissible q) (e : E n) (b : Bool) :
      occurs I hp h (stream p (word I e b)) ↔ Hit I p (Fintype.card (Col U n)) e b := by
    exact actual_hit hp h e b _ (.inl (fun i _ => stream_ok p (checked I e b).1.1 i))
  constructor
  · rintro ⟨p,hp,hs⟩
    obtain ⟨q,h⟩ := (setup I hp).choose
    exact ⟨p,hp,q,h,fun e b => (equiv hp h e b).trans (hs e b)⟩
  · rintro ⟨p,hp,q,h,hs⟩
    exact ⟨p,hp,fun e b => (equiv hp h e b).symm.trans (hs e b)⟩

/-- The offset parameter can be fixed before choosing the order, simultaneously
    for every desired pattern. -/
theorem uniform (g : Simple I) :
    ∃ (q : ℚ) (ha : ∀ (o : ℕ → Col U n) (ho : Ordered (Fintype.card (Col U n)) o),
      (setup I ho).Admissible q),
      ∀ S : E n → Prop, LinearForest I S ↔
      ∃ (o : ℕ → Col U n) (ho : Ordered (Fintype.card (Col U n)) o),
        ∀ e b, occurs I ho (ha o ho) (stream o (word I e b)) ↔ S e := by
  classical
  have empty : LinearForest I (fun _ => False) := by
    refine ⟨fun u => (Fintype.equivFin U u).val,?_,fun _ h => False.elim h⟩
    exact fun _ _ he => (Fintype.equivFin U).injective (Fin.ext he)
  obtain ⟨p,hp,_⟩ := (patterns g _).mp empty
  obtain ⟨q,hq⟩ := (setup I hp).choose
  have ha (a : ℕ → Col U n) (h : Ordered (Fintype.card (Col U n)) a) :
      (setup I h).Admissible q := by
    have he : (setup I h).margin = (setup I hp).margin := by
      simp only [Code.margin,Code.core,Code.aux,after_append,after_map]
      rfl
    refine ⟨hq.left,hq.right,?_⟩
    rw [he];exact hq.fine
  refine ⟨q,ha,fun S => ?_⟩
  rw [patterns g S]
  have equiv (a : ℕ → Col U n) (h : Ordered (Fintype.card (Col U n)) a) (e : E n) (b : Bool) :
      occurs I h (ha a h) (stream a (word I e b)) ↔ Hit I a (Fintype.card (Col U n)) e b := by
    exact actual_hit h (ha a h) e b _ (.inl (fun i _ => stream_ok a (checked I e b).1.1 i))
  constructor
  · rintro ⟨a,h,hs⟩
    exact ⟨a,h,fun e b => (equiv a h e b).trans (hs e b)⟩
  · rintro ⟨a,h,hs⟩
    exact ⟨a,h,fun e b => (equiv a h e b).symm.trans (hs e b)⟩

theorem same_rotation {p : ℕ → Col U n} (ho : Ordered m o) (hp : Ordered m p)
    {q : ℝ} (ha : (setup I ho).Admissible q) (hb : (setup I hp).Admissible q)
    (i j : ℕ) (h : o i = p j) :
    ((setup I ho).book q ha).rotations i = ((setup I hp).book q hb).rotations j := by
  simp only [Input.rotations,letter,Input.rows,Code.book,Code.core,Code.aux,setup,Code.make,
    List.map_append,List.map_map,Function.comp_def,valAt,col,outCol,h]
  rfl

#print axioms Codes.Graph.same_rotation
#print axioms Codes.Graph.uniform
#print axioms Codes.neg_returns
#print axioms Codes.Graph.actual_hit
#print axioms Codes.Graph.rotations_iff
end Graph
end
end Codes

