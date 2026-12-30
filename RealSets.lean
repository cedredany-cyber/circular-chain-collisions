import CoordinatesFinite
import Valuation
namespace SignedWalk.Circle.Radix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

open Hull
namespace Measure

variable {Q : ℝ} {k : ℕ} {S T : Shape} {M : ℕ → Vec}

theorem scaled_simplex (Q : ℝ) (k : ℕ) (M : ℕ → Vec) (p q : Plane) :
    scale Q (simplexJoin (poleSet k M) p q) =
      simplexJoin (poleSet k (dilate Q M)) (contract Q p) (contract Q q) := by
  have e : image Q (fun z => z=p ∨ z=q) =
      fun z => z=contract Q p ∨ z=contract Q q := by
    funext z
    apply propext
    constructor
    · rintro ⟨_,rfl|rfl,rfl⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl|rfl)
      · exact ⟨p,Or.inl rfl,rfl⟩
      · exact ⟨q,Or.inr rfl,rfl⟩
  funext x y
  unfold simplexJoin
  rw [← e,scaled_full];rfl

theorem scaled_union (Q : ℝ) (k : ℕ) (S T : Shape) :
    spatialSet k (scale Q (union S T)) = spatialSet k (scale Q S) ∪ spatialSet k (scale Q T) := by
  rw [← spatial_or]
  have e : scale Q (union S T) = fun p a => scale Q S p a ∨ scale Q T p a := by
    funext x y
    apply propext
    constructor
    · rintro ⟨p,a,h|h,rfl,rfl⟩
      · exact .inl ⟨p,a,h,rfl,rfl⟩
      · exact .inr ⟨p,a,h,rfl,rfl⟩
    · rintro (⟨p,a,h,rfl,rfl⟩|⟨p,a,h,rfl,rfl⟩)
      · exact ⟨p,a,.inl h,rfl,rfl⟩
      · exact ⟨p,a,.inr h,rfl,rfl⟩
  rw [e]

def cut (k : ℕ) (M : ℕ → Vec) := ∀ i ≤ k, ∀ j ≥ k, M i j = 0

lemma pieces_cut (hm : cut k M) (h : Pieces (poleSet k M) S) :
    ∀ x y, S x y → ∀ j ≥ k, y j = 0 := by
  induction h with
  | one p q =>
    intro x y g
    unfold simplexJoin at g
    induction g with
    | plane _ => exact fun _ _ => rfl
    | pole a =>
      obtain ⟨i,hi,rfl⟩ := a
      exact hm i hi
    | join _ _ _ _ f g => intro j hj; simp [vmix,f j hj,g j hj]
  | more _ _ f g =>
    intro x y a
    exact Or.elim a (f x y) (g x y)

lemma inter_thin (pos : 0 < Q) (hm : cut k M) (hs : Pieces (poleSet k M) S)
    (ht : Pieces (poleSet k M) T) (small : thin S T) :
    ∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧
      ∀ x ∈ spatialSet k (scale Q S) ∩ spatialSet k (scale Q T), a*x 0 + b*x 1 = 0 := by
  obtain ⟨a,b,nz,f⟩ := small
  refine ⟨a,b,nz,?_⟩
  rintro _ ⟨⟨_,_,⟨p,v,hp,rfl,rfl⟩,rfl⟩,⟨_,_,⟨q,w,hq,rfl,rfl⟩,e⟩⟩
  rw [coord_scale,coord_scale] at e
  have ee : Hull.coord k p v = Hull.coord k q w := by
    funext j
    exact mul_left_cancel₀ pos.ne' (congrFun e.symm j)
  have he := same_vector (pieces_cut hm hs p v hp) (pieces_cut hm ht q w hq) ee
  have ep := same_point ee
  subst q
  subst w
  simp only [coord_zero,coord_one,contract]
  linarith only [congrArg (fun z => Q*z) (f p v hp hq)]

#print axioms scaled_simplex
#print axioms inter_thin

end Measure

end
end SignedWalk.Circle.Radix
