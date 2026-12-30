/-
Concrete fibres, exact return tests, and stars supporting disagreement columns.
-/
import CodesGraph
import CodesMatrix

namespace Codes.Graph
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {U : Type} {n : ℕ}

structure Simple (I : Inc U n) : Prop where
  ends : ∀ i, ∃ u v, u ≠ v ∧ ∀ z, I z i = true ↔ z = u ∨ z = v
  unique : ∀ i j u v, u ≠ v → I u i = true → I v i = true →
    I u j = true → I v j = true → i = j

def word (I : Inc U n) (e : E n) (b : Bool) : GW U n := pack (formula I) (assign I e b)
def D (I : Inc U n) (e : E n) : Col U n → Bool := diff (word I e false) (word I e true)
def marker (u : U) : Col U n := T (.bit (.x u))
def priv (i : E n) (p : Bool) : Col U n := some (.bit (.z i),p)

lemma checked (I : Inc U n) (e : E n) (b : Bool) :
    Normal (word I e b) ∧ Checks (formula I) (word I e b) :=
  ⟨signed_pack _ _,check_pack (assign_ok I e b)⟩

lemma output_key (I : Inc U n) (e f : E n) (b c : Bool) :
    output view (word I e b) = output view (word I f c) ↔ e = f := by
  unfold word
  rw [output_iff]
  constructor
  · intro h
    simpa [view,assign] using h (.sel e)
  · rintro rfl i
    cases i <;> rfl

lemma word_inj (I : Inc U n) (e f : E n) (b c : Bool) :
    word I e b = word I f c ↔ e = f ∧ b = c := by
  constructor
  · intro h
    have he := (output_key I e f b c).mp (congrArg (output view) h)
    subst f
    have hw := congrArg unpack h
    simp only [word,unpack_pack] at hw
    exact ⟨rfl,by simpa [assign] using congrFun hw (.z e)⟩
  · rintro ⟨rfl,rfl⟩;rfl

theorem normalized (I : Inc U n) (w : GW U n) :
    Normal w ∧ Checks (formula I) w ↔ ∃ e b, w = word I e b := by
  rw [cert_iff]
  constructor
  · rintro ⟨v,hv,rfl⟩
    obtain ⟨e,b,rfl⟩ := (models_iff I v).mp hv
    exact ⟨e,b,rfl⟩
  · rintro ⟨e,b,rfl⟩
    exact ⟨_,assign_ok I e b,rfl⟩

theorem fibre (I : Inc U n) (e : E n) (b : Bool) (w : GW U n) :
    ((Normal w ∧ Checks (formula I) w) ∧ output view w = output view (word I e b)) ↔
      ∃! c, w = word I e c := by
  rw [normalized]
  constructor
  · rintro ⟨⟨f,c,rfl⟩,he⟩
    have := (output_key _ _ _ _ _).mp he
    subst f
    exact ⟨c,rfl,fun _ h => ((word_inj _ _ _ _ _).mp h).2.symm⟩
  · rintro ⟨c,rfl,_⟩
    exact ⟨⟨e,c,rfl⟩,(output_key I e e c b).mpr rfl⟩

lemma diff_eq (I : Inc U n) (e : E n) (b : Bool) :
    diff (word I e b) (word I e (!b)) = D I e := by
  cases b
  · rfl
  · funext i; simp [D,diff,ne_comm]

/-- The nonempty algebraic returns are exactly the whole disagreement sets.
This holds for both choices of the hidden bit in the fibre. -/
theorem return_exact (I : Inc U n) (e : E n) (b : Bool)
    (cells : List (Cell (Var U n) (Idx U n))) (s : Col U n → Bool)
    (ne : ∃ a, s a = true) :
    Returns (formula I) view cells (word I e b) s ↔ s = D I e := by
  have hc := checked I e b
  rw [returns_iff hc.1 hc.2,fibre]
  constructor
  · rintro ⟨c,hc',_⟩
    have hs := diff_flip hc.1.1 s
    rw [hc'] at hs
    have neq : b ≠ c := by
      intro he;subst c
      obtain ⟨i,hi⟩ := ne
      have hh := congrFun hs i
      simp [diff,hi] at hh
    have : c = !b := by cases b <;> cases c <;> simp_all
    rw [this,diff_eq] at hs
    exact hs.symm
  · intro he
    rw [he,← diff_eq I e b,flip_diff hc.1.1 (checked I e (!b)).1.1]
    exact ⟨!b,rfl,fun _ h => ((word_inj _ _ _ _ _).mp h).2.symm⟩

lemma marker_iff (I : Inc U n) (e : E n) (u : U) :
    D I e (marker u) = true ↔ I u e = true := by
  cases hi : I u e <;> simp [D,diff,marker,word,T,pack,cellsOf,assign,hi,sign]

lemma private_iff (I : Inc U n) (e i : E n) (p : Bool) :
    D I e (priv i p) = true ↔ i = e := by
  by_cases h : i = e <;> cases p <;> simp [D,diff,priv,word,pack,cellsOf,assign,h,sign]

lemma guard_gap (I : Inc U n) (e : E n) (p : Bool) :
    D I e (some (.guard,p)) = false := by cases p <;> simp [D,diff,word,pack,cellsOf]

lemma no_ref (I : Inc U n) (e : E n) : D I e none = false := by simp [D,diff,word,pack]

lemma whole_pairs (I : Inc U n) (e : E n) (a : Cell (Var U n) (Idx U n)) :
    D I e (T a) = D I e (F a) := by simp [D,diff,word,T,F,pack]

lemma private_slack (I : Inc U n) (e i : E n) (p : Bool) :
    (D I e (some (.light (.edge i),p)) = true ↔ i = e) ∧
    (D I e (some (.heavy (.edge i),p)) = true ↔ i = e) := by
  by_cases h : i = e <;> cases p <;>
    simp [D,diff,word,pack,cellsOf,value,formula,two,realLit,pos,neg,assign,sl,h,sign]

variable {I : Inc U n}

lemma endpoint (g : Simple I) (e : E n) : ∃ u, I u e = true := by
  obtain ⟨u,v,_,h⟩ := g.ends e
  exact ⟨u,(h u).2 (.inl rfl)⟩

lemma clause_star (g : Simple I) (j : Idx U n) :
    ∃ u, ∀ e, I u e = false → value (formula I) (assign I e false) j =
      value (formula I) (assign I e true) j := by
  obtain ⟨a,_⟩ := endpoint g (last n)
  have hp (s : Option U) (i e : E n) :
      assign I e false (prev s i) = assign I e true (prev s i) := by rw [prior,prior]
  have hi (s : Option U) (i e : E n) :
      assign I e false (input I s i) = assign I e true (input I s i) := by rw [entry,entry]
  cases j with
  | vert u => exact ⟨u,fun e h => by simp [value,formula,two,realLit,pos,neg,assign,h]⟩
  | edge i =>
    obtain ⟨u,hu⟩ := endpoint g i
    refine ⟨u,fun e he => ?_⟩
    have hne : i ≠ e := by rintro rfl;rw [hu] at he;contradiction
    simp [value,formula,two,realLit,pos,neg,assign,hne]
  | fwd u i | rev u i =>
    refine ⟨u,fun e he => ?_⟩
    cases h : I u i
    · simp [value,formula,h,unitC,realLit,neg,assign]
    · have hne : i ≠ e := by rintro rfl;rw [h] at he;contradiction
      simp [value,formula,h,realLit,pos,neg,assign,he,hne]
  | _ =>
    refine ⟨a,fun e _ => ?_⟩
    simp only [value,formula,unitC,two,realLit,pos,neg,ite_true,Bool.false_eq_true,ite_false,hp,hi]
    rfl

theorem column_star (g : Simple I) (c : Col U n) :
    ∃ u, ∀ e, D I e c = true → I u e = true := by
  obtain ⟨a,_⟩ := endpoint g (last n)
  rcases c with _|⟨i,p⟩
  · exact ⟨a,fun e h => by rw [no_ref] at h; contradiction⟩
  cases i with
  | guard => exact ⟨a,fun e h => by rw [guard_gap] at h;contradiction⟩
  | bit x =>
    cases x with
    | x u =>
      refine ⟨u,fun e h => ?_⟩
      cases p
      · rw [← marker_iff I e u];unfold marker;rw [whole_pairs];exact h
      · exact (marker_iff _ _ _).mp h
    | z i =>
      obtain ⟨u,hu⟩ := endpoint g i
      exact ⟨u,fun e h => by rw [← (private_iff I e i p).mp h];exact hu⟩
    | _ =>
      refine ⟨a,fun e h => ?_⟩
      cases p <;> simp [D,diff,word,pack,cellsOf,assign] at h
  | light j | heavy j =>
    obtain ⟨u,hu⟩ := clause_star g j
    refine ⟨u,fun e h => ?_⟩
    cases hi : I u e
    · cases p <;> simp [D,diff,word,pack,cellsOf,hu e hi] at h
    · rfl

#print axioms Codes.Graph.normalized
#print axioms Codes.Graph.fibre
#print axioms Codes.Graph.return_exact
#print axioms Codes.Graph.private_slack
#print axioms Codes.Graph.column_star
end Codes.Graph

