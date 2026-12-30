/-
Direct Euclidean congruence and normalization of the pole gauge.
-/
import Bars
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

namespace SignedWalk.Circle.Direct
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000

/-- Dimension k+2. The first pair is the chain plane. -/
abbrev Space (k : ℕ) := Plane × (Fin k → ℝ)
variable {k : ℕ}

def extend (x : Fin k → ℝ) (i : ℕ) := if h : i < k then x ⟨i,h⟩ else 0
def project (x : Bars.Vec) (i : Fin k) := x i.val

theorem finite_zero (x : Bars.Vec) (n : ℕ) (h : Bars.dot n x x = 0) :
    ∀ i < n, x i = 0 := by
  induction n with
  | zero => intro i hi;omega
  | succ n ih =>
    rw [Bars.dot] at h
    have hh := Bars.dot_pos n x
    have hz : x n = 0 := by nlinarith
    rw [hz,mul_zero,add_zero] at h
    intro i hi
    by_cases he : i=n
    · rwa [he]
    · exact ih h _ (by omega)

theorem finite_add (x y z : Fin k → ℝ) (n : ℕ) :
    Bars.dot n (extend (x+y)) (extend z) =
    Bars.dot n (extend x) (extend z) + Bars.dot n (extend y) (extend z) := by
  induction n with
  | zero => simp [Bars.dot]
  | succ n ih =>
    simp only [Bars.dot,ih]
    by_cases h : n < k <;> simp [extend,h]; ring

theorem finite_smul (x z : Fin k → ℝ) (a : ℝ) (n : ℕ) :
    Bars.dot n (extend (a • x)) (extend z) = a * Bars.dot n (extend x) (extend z) := by
  induction n with
  | zero => simp [Bars.dot]
  | succ n ih =>
    simp only [Bars.dot,ih]
    by_cases h : n < k <;> simp [extend,h]; ring

def ip (x y : Space k) := x.1.1*y.1.1+x.1.2*y.1.2+
    Bars.dot k (extend x.2) (extend y.2)

lemma comm (x y : Space k) : ip x y = ip y x := by
  unfold ip
  rw [Bars.dot_symm]
  ring

lemma addL (x y z : Space k) : ip (x+y) z = ip x z + ip y z := by
  simp only [ip,Prod.fst_add,Prod.snd_add,finite_add]
  ring

lemma smulL (a : ℝ) (x y : Space k) : ip (a • x) y = a*ip x y := by
  simp only [ip,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,finite_smul]
  ring

lemma subL (x y z : Space k) : ip (x-y) z = ip x z - ip y z := by
  rw [sub_eq_add_neg,addL,← neg_one_smul ℝ y,smulL]
  ring
lemma subR (x y z : Space k) : ip x (y-z) = ip x y - ip x z := by
  rw [comm,subL,comm y,comm z]
lemma addR (x y z : Space k) : ip x (y+z) = ip x y + ip x z := by
  rw [comm,addL,comm y,comm z]
lemma smulR (a : ℝ) (x y : Space k) : ip x (a • y) = a*ip x y := by
  rw [comm,smulL,comm y]
@[simp] lemma zeroL (x : Space k) : ip 0 x = 0 := by
  simpa using smulL 0 x x
@[simp] lemma zeroR (x : Space k) : ip x 0 = 0 := by rw [comm,zeroL]

lemma definite (x : Space k) (h : ip x x = 0) : x = 0 := by
  unfold ip at h
  have hn := Bars.dot_pos k (extend x.2)
  have hz : Bars.dot k (extend x.2) (extend x.2) = 0 := by nlinarith
  apply Prod.ext
  · apply Prod.ext
    · change x.1.1 = 0
      nlinarith
    · change x.1.2 = 0
      nlinarith
  · funext i
    have hh := finite_zero _ k hz i.val i.isLt
    simpa [extend,i.isLt] using hh

def sd (x y : Space k) := ip (x-y) (x-y)
lemma sd_eq (x y : Space k) : sd x y = ip x x + ip y y - 2*ip x y := by
  rw [sd,subL,subR,subR,comm y x];ring
lemma sd_zero (x : Space k) : sd x x = 0 := by simp [sd]
lemma sd_eq_zero {x y : Space k} (h : sd x y = 0) : x=y := sub_eq_zero.mp (definite _ h)

def reflect (u x : Space k) := x - (2*ip x u/ip u u) • u

lemma ip_ne {u : Space k} (h : u ≠ 0) : ip u u ≠ 0 := fun he => h (definite _ he)

lemma reflect_ip {u : Space k} (h : u≠0) (x y : Space k) :
    ip (reflect u x) (reflect u y) = ip x y := by
  unfold reflect
  rw [subL,subR,smulL,subR,smulR,smulR,comm y u]
  have hv := ip_ne h
  field_simp
  ring

lemma reflect_sub (u x y : Space k) : reflect u (x-y) = reflect u x - reflect u y := by
  simp only [reflect,subL,mul_sub,sub_div,sub_smul]
  abel

lemma reflect_cancel {u : Space k} (h : u≠0) (x : Space k) :
    reflect u (reflect u x) = x := by
  have he : ip (reflect u x) u = -ip x u := by
    rw [reflect,subL,smulL,div_mul_cancel₀ _ (ip_ne h)]
    ring
  rw [reflect,he,mul_neg,neg_div,neg_smul,reflect]
  simp

/-- Sign is +1 for direct motions and -1 for reversing motions. -/
inductive Signed : ℝ → (Space k → Space k) → Prop
  | translate (t : Space k) : Signed 1 (fun x => x+t)
  | mirror (v : Space k) (h : v ≠ 0) : Signed (-1) (reflect v)
  | comp {s t : ℝ} {f g : Space k → Space k}
      (hf : Signed s f) (hg : Signed t g) : Signed (s*t) (fun x => f (g x))

variable {s : ℝ} {f : Space k → Space k}
lemma Signed.ident : Signed 1 (fun x : Space k => x) := by
  simpa using Signed.translate (0 : Space k)

lemma Signed.sign (a : Signed s f) : s=1 ∨ s= -1 := by
  induction a with
  | translate => exact .inl rfl
  | mirror => exact .inr rfl
  | comp _ _ ha hb => rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> norm_num

lemma Signed.metric (a : Signed s f) (x y : Space k) : sd (f x) (f y) = sd x y := by
  induction a generalizing x y with
  | translate t => simp [sd]
  | mirror u h => rw [sd,← reflect_sub,reflect_ip h];rfl
  | comp _ _ ha hb => rw [ha,hb]

lemma Signed.undo (a : Signed s f) :
    ∃ g, Signed s g ∧ (∀ x, g (f x) = x) ∧ (∀ x, f (g x) = x) := by
  induction a with
  | translate t => exact ⟨_,Signed.translate (-t),by simp,by simp⟩
  | mirror u h => exact ⟨reflect u,.mirror u h,reflect_cancel h,reflect_cancel h⟩
  | @comp s t f g _ _ ha hb =>
    obtain ⟨u,hu,lu,ru⟩ := ha
    obtain ⟨v,hv,lv,rv⟩ := hb
    exact ⟨_,by rw [mul_comm];exact hv.comp hu,fun x => by rw [lu,lv],fun x => by simp only [rv,ru]⟩

lemma bisector (x y : Space k) :
    ∃ (r : ℝ) (g : Space k → Space k), Signed r g ∧ g x = y ∧
      ∀ p : Space k, sd p x = sd p y → g p = p := by
  by_cases h : x=y
  · subst y;exact ⟨_,_,Signed.ident,rfl,fun _ _ => rfl⟩
  have hn := sub_ne_zero.mpr h
  have hm := (Signed.translate y).comp ((Signed.mirror (x-y) hn).comp (Signed.translate (-x)))
  refine ⟨_,_,hm,?_,?_⟩
  · simp [reflect]
  · intro p hp
    have hu : 2*ip (p + -x) (x-y) = -ip (x-y) (x-y) := by
      rw [← sub_eq_add_neg,subL,subR,subR,subL,subR,subR,comm y x]
      rw [sd_eq,sd_eq] at hp
      linarith
    dsimp only [reflect]
    rw [hu,neg_div,div_self (ip_ne hn),neg_one_smul]
    abel

theorem align {I : Type} (x y : I → Space k)
    (h : ∀ i j, sd (x i) (x j) = sd (y i) (y j)) (l : List I) :
    ∃ (r : ℝ) (g : Space k → Space k), Signed r g ∧ ∀ i ∈ l, g (x i) = y i := by
  induction l with
  | nil => exact ⟨_,_,Signed.ident,by simp⟩
  | cons j l ih =>
    obtain ⟨s,f,hs,hf⟩ := ih
    obtain ⟨t,g,ht,hg,fixg⟩ := bisector (f (x j)) (y j)
    refine ⟨_,_,ht.comp hs,?_⟩
    intro i hi
    rcases List.mem_cons.mp hi with rfl|hi
    · exact hg
    · have h' := hf i hi
      have hh : sd (f (x i)) (f (x j)) = sd (f (x i)) (y j) := by
        rw [hs.metric,h i j,h']
      exact (fixg _ hh).trans h'

end
end SignedWalk.Circle.Direct
