import IntegerBars
namespace SignedWalk.Circle.Radix.Size
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
open IntegerBars
variable {V C W : Type} (A : Code V C W)


def f (k : ℕ) := Hull.factor k (Hull.scaledPoles ω k 252)
def headT (k : ℕ) := f k * ((Hull.a+Hull.b)*(Hull.c+Hull.b)/2)
def slope (k : ℕ) := f k * ((Hull.a+Hull.b)*Hull.b/16)
def stock (k : ℕ) : List ℝ := headT k :: slope k ::
  (constants ++ polar k 2 ++ polar k (Bars.chord ω))

lemma tr (I : Input) (k : ℕ) : threshold I k = headT k - slope k * I.γ^2 := by
  unfold threshold headT slope f Hull.T2
  ring

lemma fixedRat (k : ℕ) : ∀ x ∈ stock k, Rational x := by
  have ha : Rational Hull.a := ⟨240,by norm_num [Hull.a]⟩
  have hb : Rational Hull.b := ⟨252^2/275,by norm_num [Hull.b]⟩
  have hc : Rational Hull.c := ⟨275,by norm_num [Hull.c]⟩
  intro x hx
  simp only [stock,List.mem_cons,List.mem_append] at hx
  rcases hx with rfl|rfl|((t|t)|t)
  · exact (factor_rat k).mul (((ha.add hb).mul (hc.add hb)).div rat_two)
  · exact (factor_rat k).mul (((ha.add hb).mul hb).div ⟨16,by norm_num⟩)
  · exact constants_rat _ t
  · exact polar_rat k rat_two _ t
  · exact polar_rat k (by rw [omega_chord];exact ⟨8/5,by norm_num⟩) _ t

lemma pol (k : ℕ) {i j : ℕ} (h : i < j) (hj : j ≤ k) :
    252 * Bars.segment ω (k-1) i j ∈ stock k := by
  have hn : k-1+1=k := by omega
  rw [Bars.all_segments _ _ h (by omega),hn]
  simp only [stock,List.mem_cons,List.mem_append]
  right;right
  split
  · exact .inl (.inr (List.mem_map.mpr ⟨k-j,List.mem_range.mpr (by omega),rfl⟩))
  · exact .inr (List.mem_map.mpr ⟨k-j,List.mem_range.mpr (by omega),rfl⟩)

lemma fixed_mem {x : ℝ} (k : ℕ) (h : x ∈ constants) : x ∈ stock k := by
  simp [stock,h]

lemma radius_mem (k : ℕ) : Bars.R₀ ∈ stock k :=
  fixed_mem k (by simp [constants])

lemma negs (k : ℕ) : 0 ≤ slope k := by
  have hf : 0 < f k := Hull.concrete_factor_pos _ omega_signs.1 omega_signs.2 k
  unfold slope Hull.b Hull.a
  positivity

lemma upper (I : Input) (k : ℕ) : threshold I k ≤ headT k := by
  rw [tr];exact sub_le_self _ (mul_nonneg (negs _) (sq_nonneg _))

lemma smallChord (w : State) : Bars.chord w ≤ 2 := by
  have hx : -1 ≤ w.val.1 := by nlinarith [w.property,sq_nonneg w.val.2]
  nlinarith [Bars.chord_sq w]

lemma stockBound (xs : List ℝ) : ∃ t : ℕ, ∀ x ∈ xs, x ≤ (2:ℝ)^t := by
  induction xs with
  | nil => exact ⟨0,by simp⟩
  | cons y ys ih =>
    obtain ⟨s,hs⟩ := ih
    obtain ⟨r,hr⟩ := exists_nat_gt y
    refine ⟨r+s,fun x hx => ?_⟩
    rw [List.mem_cons] at hx
    rcases hx with rfl|hx
    · have hp : (r:ℝ) ≤ 2^r := by exact_mod_cast (Nat.lt_two_pow_self (n:=r)).le
      exact hr.le.trans (hp.trans (pow_le_pow_right₀ (by norm_num) (by omega)))
    · exact (hs x hx).trans (pow_le_pow_right₀ (by norm_num) (by omega))

#print axioms fixedRat
#print axioms stockBound
#print axioms smallChord

end
end SignedWalk.Circle.Radix.Size
