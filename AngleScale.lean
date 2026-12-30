import Equal
import Bars
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
Sharp physical threshold for a circle of any positive radius. The observer
has an unknown, arbitrary isometric embedding of the Euclidean plane into
the observation space. In particular this covers planar translations,
rotations and reflections. A second version includes a noisy centre.
All observations and all output labels have finite index sets.
-/
namespace SignedWalk.Circle.AngleScale
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
variable {X : Type} {D : Gauge X} {R ε : ℝ} {m : ℕ}

def turn (θ : ℝ) : State :=
  ⟨(Real.cos θ,Real.sin θ), Real.cos_sq_add_sin_sq θ⟩

/-- Distances on the source plane are Euclidean, not the product sup metric. -/
structure Placement (D : Gauge X) where
  f : Plane → X
  inj : Function.Injective f
  iso : ∀ p q, D.d (f p) (f q) = d p q

def identity : Placement ambient := ⟨id,Function.injective_id,fun _ _ ↦ rfl⟩

def translated (F : Placement D) (v : Plane) : Placement D where
  f p := F.f (shift v p)
  inj := by
    intro x y he
    simpa [shift,Prod.ext_iff] using F.inj he
  iso := by
    intro x y
    rw [F.iso]
    simp [d,shift]

def loc (F : Placement D) (R : ℝ) (z : State) (s : Word) (i : ℕ) :=
  F.f (Bars.embed R (walk (constant z) s i))

/-- If centre=false, the additional input C is arbitrary, so it cannot
convey side information. The decoder must work for every placement. -/
def Recover (D : Gauge X) (centre : Bool) (R : ℝ) (z : State) (m : ℕ) (ε : ℝ) : Prop :=
  ∃ read : (Fin (m+1) → X) → X → Fin (m+1) → Fin (m+1) → Bool,
    ∀ (F : Placement D) (s : Word) (W : Fin (m+1) → X) (C : X),
      (∀ i, D.d (loc F R z s i.val) (W i) ≤ ε) →
      (centre = true → D.d (F.f Bars.O) C ≤ ε) →
      ∀ i j, read W C i j = true ↔ loc F R z s i.val = loc F R z s j.val

def unitGauge (D : Gauge X) (hR : 0 < R) : Gauge X where
  d x y := D.d x y / R
  self x := by rw [D.self,zero_div]
  symm x y := by rw [D.symm]
  tri x y z := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (D.tri x y z) hR.le

def normalized (hR : 0 < R) (F : Placement D) (z : State) :
    Frame (constant z) (unitGauge D hR) where
  f p := F.f (Bars.embed R p)
  inj _ _ he := Bars.embed_inj hR (F.inj he)
  iso := by
    intro x y
    change D.d _ _ / R = ds x y
    rw [F.iso,Bars.d_embed hR.le,mul_div_cancel_left₀ _ hR.ne']

def extend (W : Fin (m+1) → X) (i : ℕ) := if h : i ≤ m then W ⟨i,by omega⟩ else W 0

theorem sufficient (D : Gauge X) (centre : Bool) (hR : 0 < R) (z : State)
    (small : ε < R*|z.val.2|/2) : Recover D centre R z m ε := by
  refine ⟨fun W _ i j ↦ detect (constant z) (unitGauge D hR) (extend W) i.val j.val,?_⟩
  intro F s W C h _ i j
  have hn : Noise (normalized hR F z) s (extend W) m (ε/R) := by
    intro l hl
    rw [extend,dite_eq_left hl]
    exact div_le_div_of_nonneg_right (h ⟨l,by omega⟩) hR.le
  have gap (l : ℕ) (_ : l+1<m) :
      (constant z).budget l + (constant z).budget (l+1) + 2*(ε/R) < (constant z).radius := by
    change ds z z + ds z z + 2*(ε/R) < |z.val.2|
    have h0 : ds z z = 0 := arc.self _
    rw [h0,zero_add,zero_add,←mul_div_assoc,div_lt_iff₀ hR]
    linarith
  exact collision hn gap (a:=i.val) (b:=j.val) (by omega) (by omega)

lemma translated_scale (v p : Plane) :
    shift (Bars.scale R v) (Bars.scale R p) = Bars.scale R (shift v p) := by
  simp [shift,Bars.scale,mul_add]

/-- Every pair with the indicated separation has indistinguishable
midpoint data at physical scale R, in any isometrically embedded plane. -/
lemma common (hR : 0 < R) (F : Placement D) (v x y : Plane)
    (close : R*d (shift (0,0) x) (shift v y)/2 ≤ ε) :
    let obs := F.f (Bars.scale R (mid x (shift v y)))
    D.d (F.f (Bars.scale R x)) obs ≤ ε ∧
      D.d ((translated F (Bars.scale R v)).f (Bars.scale R y)) obs ≤ ε := by
  have he : shift (0,0) x = x := by simp [shift]
  rw [he] at close
  have h : ambient.d x (shift v y) ≤ 2*(ε/R) := by
    change d x (shift v y) ≤ _
    rw [←mul_div_assoc,le_div_iff₀ hR]
    linarith
  obtain ⟨hl,hr⟩ := half x (shift v y) _ h
  dsimp only [translated]
  rw [translated_scale,F.iso,F.iso,Bars.d_scale hR.le,Bars.d_scale hR.le]
  exact ⟨(le_div_iff₀' hR).mp hl,(le_div_iff₀' hR).mp hr⟩

theorem impossible (F : Placement D) (centre : Bool) (hR : 0 < R) (z : State)
    (hz : 0 < |z.val.2|) (n : ℕ) (large : R*|z.val.2|/2 ≤ ε) :
    ¬Recover D centre R z (n+2) ε := by
  let P := walk (constant z) plus
  let T := walk (constant z) (changeLast n)
  let x := (P (n+2)).val
  let y := (T (n+2)).val
  let v := displacement x y
  let G := translated F (Bars.scale R v)
  have dsxy : d x y = 2*|z.val.2| := by
    unfold x y T
    rw [returns,symm]
    exact escapes z n
  let W := fun i : Fin (n+2+1) ↦ F.f (Bars.scale R (mid (P i.val).val (shift v (T i.val).val)))
  let C := F.f (Bars.scale R (mid Bars.O (shift v Bars.O)))
  have close (i : Fin (n+2+1)) :
      D.d (loc F R z plus i.val) (W i) ≤ ε ∧
      D.d (loc G R z (changeLast n) i.val) (W i) ≤ ε := by
    apply common hR F v (P i.val).val (T i.val).val
    have hh : d (shift (0,0) (P i.val).val) (shift v (T i.val).val) = d x y / 2 := by
      by_cases last : i.val = n+2
      · rw [last]
        exact retreat x y
      · unfold T P
        rw [same z n i.val (by omega)]
        exact advance _ x y
    rw [hh,dsxy]
    linarith
  have cc : D.d (F.f Bars.O) C ≤ ε ∧ D.d (G.f Bars.O) C ≤ ε := by
    have eq := common (ε:=ε) hR F v Bars.O Bars.O (by
      rw [show v = displacement x y from rfl,advance,dsxy]
      linarith)
    rw [show Bars.scale R Bars.O = Bars.O by simp [Bars.scale,Bars.O]] at eq
    exact eq
  rintro ⟨read,ok⟩
  let a : Fin (n+2+1) := ⟨n,by omega⟩
  let b : Fin (n+2+1) := ⟨n+2,by omega⟩
  have h₁ := ok F plus W C (fun i ↦ (close i).1) (fun _ ↦ cc.1) a b
  have h₂ := ok G (changeLast n) W C (fun i ↦ (close i).2) (fun _ ↦ cc.2) a b
  have hyes : read W C a b = true := h₂.mpr (by
    dsimp only [a,b,loc]
    rw [returns,same z n n (by omega)])
  have he : P n = P (n+2) := Bars.embed_inj hR (F.inj (h₁.mp hyes))
  have gap := escapes z n
  change ds (P n) (P (n+2)) = _ at gap
  rw [←he,show ds (P n) (P n) = 0 from arc.self _] at gap
  linarith

/-- Both variants. X may be any metric target admitting an isometric
copy of the plane. No embedding is passed to the decoder. -/
theorem exact_threshold (F : Placement D) (centre : Bool) (hR : 0 < R)
    {θ : ℝ} (hθ : 0 < θ) (hlt : θ < Real.pi) (hm : 2 ≤ m) :
    Recover D centre R (turn θ) m ε ↔ ε < R*Real.sin θ/2 := by
  have hp := Real.sin_pos_of_pos_of_lt_pi hθ hlt
  have he : |(turn θ).val.2| = Real.sin θ := abs_of_pos hp
  rw [←he]
  constructor
  · intro h
    obtain ⟨n,rfl⟩ : ∃ n, m=n+2 := ⟨m-2,by omega⟩
    exact lt_of_not_ge (fun large ↦ impossible F centre hR _ (he.symm ▸ hp) n large h)
  · exact sufficient D centre hR _

theorem planar (centre : Bool) (hR : 0 < R)
    {θ : ℝ} (hθ : 0 < θ) (hlt : θ < Real.pi) (hm : 2 ≤ m) :
    Recover ambient centre R (turn θ) m ε ↔ ε < R*Real.sin θ/2 :=
  exact_threshold identity centre hR hθ hlt hm

#print axioms sufficient
#print axioms impossible
#print axioms exact_threshold
#print axioms planar

end
end SignedWalk.Circle.AngleScale

