import CostPost
import ProdCostCode
import DTree
namespace SignedWalk.Circle.Radix.Size.Work
set_option autoImplicit false
set_option maxHeartbeats 2600000

open IntegerBars
noncomputable section
variable {V C W : Type} (A : Code V C W) {k c H : ℕ}

structure Bank (k c H : ℕ) where
  pos : 0 < c
  read : ℝ → ℤ
  exact : ∀ x ∈ stock k, (c:ℝ)*x = read x
  small : ∀ x ∈ stock k, |read x| ≤ 2^H

theorem bank_exists (k : ℕ) : ∃ c H, Nonempty (Bank k c H) := by
  classical
  obtain ⟨c,H,hc,f⟩ := fixed_exists k
  let r (x : ℝ) : ℤ := if hx : x ∈ stock k then (f x hx).choose else 0
  exact ⟨c,H,⟨⟨hc,r,fun x hx => by simpa [r,hx] using (f x hx).choose_spec.1,
    fun x hx => by simpa [r,hx] using (f x hx).choose_spec.2⟩⟩⟩

variable (b : Bank k c H)
def outputT := levelOp k c (den A) (ec A) (gnum A) (b.read (headT k)) (b.read (slope k))
def fixedBar (x : ℝ) := barOp (den A) (b.read x) (ec A)
def chainBar (i : ℕ) := barOp (den A) (b.read Bars.R₀) (ProdCost.run A (chosen A) i).num

def writeBar (e : DTree.Bar k A.m) : Op :=
  match e.val.1,e.val.2 with
  | .inl i, .inl j => fixedBar A b (252*Bars.segment ω (k-1) i.val j.val)
  | .inl _, .inr v => fixedBar A b (DTree.radial k v)
  | .inr _, .inr (.inl r) => chainBar A b (r.val-1)
  | .inr _, .inr (.inr j) =>
    if j=0 then fixedBar A b (373*Bars.a/Bars.c)
    else if j=2 then fixedBar A b 365
    else fixedBar A b (348*Bars.H/Bars.c)
  | .inr _, .inl _ => .lit 0

def ok (k c H : ℕ) (x : Op) (y : ℝ) := Certified k (pre A c H) x ∧ (x.val:ℝ) = y

def instanceOf (hm : 0 < A.m) := A.book _ (admissible A hm).2
theorem generate (hm : 0 < A.m) :
    let I := instanceOf A hm
    let u := unitQ A c
    ok A k c H (scaleOp c (den A) (ec A)) u ∧
    ok A k c H (outputT A b) ((u:ℝ)^(k+2)*threshold I k) ∧
    ∀ e : DTree.Bar k A.m, ok A k c H (writeBar A b e) (DTree.length u I.rotations e) := by
  have ha : headT k ∈ stock k := by simp [stock]
  have hb : slope k ∈ stock k := by simp [stock]
  obtain ⟨hc,hd,he,hg,hw,_⟩ := inputs A hm c H
  have small (x : ℝ) (hx : x ∈ stock k) : |b.read x| ≤ 2^pre A c H :=
    (b.small x hx).trans (pow_le_pow_right₀ (by decide) hw)
  have he' : ec A ≤ 2^pre A c H := by omega
  obtain ⟨hs,ht,hb'⟩ := post_steps (k:=k) hc hd he' hg (small _ ha) (small _ hb)
  refine ⟨⟨hs,by rw [scale_value];simp⟩,
    ⟨ht,level_value A k c _ _ (b.exact _ ha) (b.exact _ hb) (admissible A hm).2⟩,?_⟩
  have fix (x : ℝ) (hx : x ∈ stock k) :
      ok A k c H (fixedBar A b x) ((unitQ A c:ℝ)*x) := by
    have hh : |(ec A:ℤ)| ≤ 2^pre A c H := by
      rw [abs_of_nonneg (Int.natCast_nonneg _)]
      exact_mod_cast he'
    refine ⟨hb' _ _ (small _ hx) hh,?_⟩
    simpa [fixedBar] using bar_value A c x 1 (b.read x) (ec A) (b.exact _ hx) (by simp)
  have fx (x : ℝ) (hx : x ∈ constants) := fix x (fixed_mem k hx)
  have chain (i : ℕ) (hi : i < A.m) :
      ok A k c H (chainBar A b i) ((unitQ A c:ℝ)*Bars.R₀*
        Bars.chord ((instanceOf A hm).rotations i)) := by
    obtain ⟨_,h,_,eq⟩ := ProdCost.column_cost A _ (admissible A hm).2 i hi
    have hn : |(ProdCost.run A (chosen A) i).num| ≤ 2^pre A c H := by
      have l : (2*ec A:ℕ) ≤ 2^pre A c H := he
      have he'' : ((2*ec A:ℕ):ℤ) ≤ 2^pre A c H := by exact_mod_cast l
      apply le_trans _ he''
      exact (h (ProdCost.doubleY (ProdCost.run A (chosen A) i).v)
        (by simp [ProdCost.run,ProdCost.column,ProdCost.finish])).2.2
    exact ⟨hb' _ _ (small _ (radius_mem k)) hn,
      bar_value A c _ _ _ _ (b.exact _ (radius_mem k)) eq⟩
  rintro ⟨⟨i|x,j|y⟩,h⟩
  · exact fix _ (pol k h (by omega))
  · exact fx _ (DTree.radial_mem _ _)
  · exact False.elim h
  · rcases (DTree.branch x y).mp h with
      ⟨i,hi,rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact chain i hi
    · exact fx (373*Bars.a/Bars.c) (by simp [constants])
    · exact fx (348*Bars.H/Bars.c) (by simp [constants])
    · exact fx 365 (by simp [constants])
    · exact fx (348*Bars.H/Bars.c) (by simp [constants])

#print axioms bank_exists
#print axioms generate
end

end SignedWalk.Circle.Radix.Size.Work

