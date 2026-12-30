import Joined
import Forest
namespace SignedWalk.Circle.Radix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

open Hull
namespace Measure
abbrev Shape := Plane → Vec → Prop
def union (A B : Shape) : Shape := fun p a => A p a ∨ B p a
def scale (Q : ℝ) (A : Shape) : Shape :=
  fun x y => ∃ p a, A p a ∧ x=contract Q p ∧ y=contractV Q a

inductive Pieces (P : Vec → Prop) : Shape → Prop
| one (p q : Plane) : Pieces P (simplexJoin P p q)
| more {A B} : Pieces P A → Pieces P B → Pieces P (union A B)

def thin (A B : Shape) :=
  ∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ ∀ x y, A x y → B x y → a*x.1 + b*x.2 = 0

/-- Elementary volume laws, only for the finite shapes used here.
    The upper-set restriction avoids assuming finite measure of the whole space.
    VolumeLaws proves these laws for Lebesgue measure. -/
structure Laws (Q : ℝ) (k : ℕ) (M : ℕ → Vec) (μ : Shape → ℝ) : Prop where
  mono : ∀ (A B : Shape), Pieces (poleSet k M) B →
    (∀ x y, A x y → scale Q B x y) → μ A ≤ μ (scale Q B)
  add : ∀ (A B : Shape), Pieces (poleSet k M) A → Pieces (poleSet k M) B → thin A B →
    μ (scale Q (union A B)) = μ (scale Q A) + μ (scale Q B)
  simplex : ∀ p q, μ (scale Q (simplexJoin (poleSet k M) p q)) =
    |lap (k+2) (joined k (dilate Q M) (contract Q p) (contract Q q))|/fac (k+2)

variable {Q L R s v K : ℝ} {k : ℕ} {M : ℕ → Vec} {μ : Shape → ℝ}
theorem pieces (P : Vec → Prop) (L R s v K : ℝ) : Pieces P (blocks P L R s v K) :=
  .more (.more (.one _ _) (.one _ _)) (.more (.one _ _) (.one _ _))

theorem halves {P : Vec → Prop} (l : 0 < L) (r : 0 < R) (k : 0 < K)
    (sg : s=1 ∨ s= -1) (zero : vHull P noVec) (v : ℝ) :
    thin (simplexJoin P (-L,0) (v,s*K)) (simplexJoin P (R,0) (v,s*K)) := by
  refine ⟨K,-v*s,Or.inl k.ne',fun x y h g => ?_⟩
  linarith only [intersection_vertical l r k sg zero h g]

theorem evaluate (laws : Laws Q k M μ) (zero : vHull (poleSet k M) noVec)
    (l : 0 < L) (r : 0 < R) (ht : 0 < K) (sg : s=1 ∨ s= -1) (v : ℝ) :
    μ (scaledBlocks Q (poleSet k M) L R s v K) =
    fanVol k (dilate Q M) (stretch Q (coneFan L R 0 c v K s)) := by
  let P := poleSet k M
  let A := simplexJoin P (-L,0) (0,s*c)
  let B := simplexJoin P (R,0) (0,s*c)
  let C := simplexJoin P (-L,0) (v,-s*K)
  let D := simplexJoin P (R,0) (v,-s*K)
  have t : thin (union A B) (union C D) := by
    refine ⟨0,1,Or.inr one_ne_zero,fun x y a b => ?_⟩
    simpa using intersection_horizontal l r ht sg zero (v:=v) (x:=x) (y:=y) a b
  have neg : -s=1 ∨ -s= -1 := by rcases sg with rfl|rfl <;> simp
  change μ (scale Q (union (union A B) (union C D))) = _
  rw [laws.add _ _ (.more (.one _ _) (.one _ _)) (.more (.one _ _) (.one _ _)) t,
      laws.add A B (.one _ _) (.one _ _) (halves l r (by norm_num [c] : 0 < c) sg zero 0),
      laws.add C D (.one _ _) (.one _ _) (halves l r ht neg zero v)]
  unfold A B C D P
  simp only [laws.simplex,coneFan,stretch,List.map_cons,List.map_nil,fanVol,add_zero,add_assoc]
#print axioms evaluate
end Measure

namespace Edge
open Measure Codes.Graph
variable {U : Type} [Fintype U] {n m : ℕ} (G : Inc U n) {o : ℕ → Col U n} (perm : Codes.Ordered m o)

def body (Q : ℝ) (k m : ℕ) (p : ℕ → Plane) (A B C D : Plane) :=
  Hull.full (Hull.poleSet k (Hull.dilate Q (Hull.actual pole k))) (Input.labels p m A B C D)

/-- The input is a list of bar equations at the physical scale.
    The measure hypotheses do not mention codes, signs or winners. -/
theorem volume_test {q : ℝ} (h : (enc G perm).Admissible q)
    {Q : ℝ} (pos : 0 < Q) (k : ℕ) (μ : Shape → ℝ)
    (laws : Laws Q k (actual pole k) μ)
    (p : ℕ → Plane) (A B C D' : Plane)
    (bar : Bars.Framework Q ((enc G perm).book q h).rotations m p A B C D') :
    let I := (enc G perm).book q h
    let W := body Q k m p A B C D'
    ∃ x u v w z, Bars.coded Q I.rotations m p A B C D' x u v w z ∧
      (Q^(k+2) * (mult k * Hull.T2 I.γ) < μ W ↔
       Input.ok A B C D' ∧ ∃ e b, matchesFibre G perm x e b ∧
         μ W = Q^(k+2) * (mult k * score G perm q e) ∧
         ∀ i j, i < j → j ≤ m → (p i = p j ↔ Codes.restrict o i j = D G e)) := by
  let I := (enc G perm).book q h
  let W := body Q k m p A B C D'
  let M := actual pole k
  obtain ⟨x,u,v,w,z,hc⟩ := (Bars.framework_iff pos _ _ _ _ _ _ _).mp bar
  obtain ⟨L,R,s,y,K,l,r,t,_,sg,cover,exactHull,select⟩ :=
    graph_joined G perm h pos k p A B C D' x u v w z hc
  let Bk := blocks (poleSet k M) L R s y K
  have eq := Measure.evaluate laws (center pole (by rw [pole_x];norm_num) k)
    (by linarith : 0 < L) (by linarith : 0 < R) (by linarith : 0 < K) sg y
  have upper : μ W ≤ μ (Measure.scale Q Bk) := laws.mono W Bk (pieces _ _ _ _ _ _) cover
  have same (a : Input.ok A B C D') : μ W = μ (Measure.scale Q Bk) := by
    exact congrArg μ (funext fun i => funext fun j => propext ⟨cover i j,(exactHull a).1 i j⟩)
  refine ⟨x,u,v,w,z,hc,?_⟩
  constructor
  · intro big
    obtain ⟨ok,e,b,fit,pairs⟩ := select.mp (lt_of_lt_of_le big (upper.trans eq.le))
    refine ⟨ok,e,b,fit,?_,pairs⟩
    have hz : I.Z x = heightKey G perm q e := by
      rcases fit with a|a
      · exact keyed G perm h x e b false a
      · exact keyed G perm h x e b true a
    have hs : I.score x = score G perm q e := by
      change (Hull.a+Hull.b)*(Hull.c+Hull.b*I.Z x)/2 = _
      rw [hz];rfl
    exact ((same ok).trans eq).trans ((exactHull ok).2.trans (by rw [← hs]))
  · rintro ⟨ok,e,b,fit,_,pairs⟩
    exact (select.mpr ⟨ok,e,b,fit,pairs⟩).trans_eq ((same ok).trans eq).symm

#print axioms volume_test
end Edge

end
end SignedWalk.Circle.Radix
