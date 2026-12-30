import Spatial
import SizeData
import Mathlib.Data.Fintype.Sum
namespace Codes.Graph.Census
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
variable (U V C : Type) [Fintype U] [Fintype V] [Fintype C] (n : ℕ)

def eqVar : Var U n ≃ E n ⊕ Option U × E n ⊕ Unit ⊕ U ⊕ E n where
  toFun
    | .sel x0 => .inl x0
    | .pref x0 x1 => .inr (.inl (x0,x1))
    | .off => .inr (.inr (.inl ()))
    | .x x0 => .inr (.inr (.inr (.inl x0)))
    | .z x0 => .inr (.inr (.inr (.inr (x0))))
  invFun
    | .inl x0 => .sel x0
    | .inr (.inl (x0,x1)) => .pref x0 x1
    | .inr (.inr (.inl ())) => .off
    | .inr (.inr (.inr (.inl x0))) => .x x0
    | .inr (.inr (.inr (.inr (x0)))) => .z x0
  left_inv := by intro x; cases x <;> rfl
  right_inv := by intro x; rcases x with x|⟨_,_⟩|⟨⟩|x|x <;> rfl

lemma cardVar : Fintype.card (Var U n) = 1+(Fintype.card U+2)*(n+1)+Fintype.card U+(n+1) := by
  rw [Fintype.card_congr (eqVar U n)]
  simp [E]
  ring

def eqVisible : Visible U n ≃ E n ⊕ Option U × E n ⊕ Unit where
  toFun
    | .sel x0 => .inl x0
    | .pref x0 x1 => .inr (.inl (x0,x1))
    | .off => .inr (.inr (()))
  invFun
    | .inl x0 => .sel x0
    | .inr (.inl (x0,x1)) => .pref x0 x1
    | .inr (.inr (())) => .off
  left_inv := by intro x; cases x <;> rfl
  right_inv := by intro x; rcases x with x|⟨_,_⟩|⟨⟩ <;> rfl

lemma cardVisible : Fintype.card (Visible U n) = 1+(Fintype.card U+2)*(n+1) := by
  rw [Fintype.card_congr (eqVisible U n)]
  simp [E]
  ring

def eqIdx : Idx U n ≃ Unit ⊕ Option U × E n ⊕ Option U × E n ⊕ Option U × E n ⊕ E n ⊕ Unit ⊕ U ⊕ E n ⊕ U × E n ⊕ U × E n where
  toFun
    | .zero => .inl ()
    | .left x0 x1 => .inr (.inl (x0,x1))
    | .right x0 x1 => .inr (.inr (.inl (x0,x1)))
    | .both x0 x1 => .inr (.inr (.inr (.inl (x0,x1))))
    | .excl x0 => .inr (.inr (.inr (.inr (.inl x0))))
    | .one => .inr (.inr (.inr (.inr (.inr (.inl ())))))
    | .vert x0 => .inr (.inr (.inr (.inr (.inr (.inr (.inl x0))))))
    | .edge x0 => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl x0)))))))
    | .fwd x0 x1 => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (x0,x1)))))))))
    | .rev x0 x1 => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ((x0,x1))))))))))
  invFun
    | .inl () => .zero
    | .inr (.inl (x0,x1)) => .left x0 x1
    | .inr (.inr (.inl (x0,x1))) => .right x0 x1
    | .inr (.inr (.inr (.inl (x0,x1)))) => .both x0 x1
    | .inr (.inr (.inr (.inr (.inl x0)))) => .excl x0
    | .inr (.inr (.inr (.inr (.inr (.inl ()))))) => .one
    | .inr (.inr (.inr (.inr (.inr (.inr (.inl x0)))))) => .vert x0
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl x0))))))) => .edge x0
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (x0,x1))))))))) => .fwd x0 x1
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ((x0,x1)))))))))) => .rev x0 x1
  left_inv := by intro x; cases x <;> rfl
  right_inv := by intro x; rcases x with ⟨⟩|⟨_,_⟩|⟨_,_⟩|⟨_,_⟩|x|⟨⟩|x|x|⟨_,_⟩|⟨_,_⟩ <;> rfl

lemma cardIdx : Fintype.card (Idx U n) = 2+Fintype.card U+5*(Fintype.card U+1)*(n+1) := by
  rw [Fintype.card_congr (eqIdx U n)]
  simp [E]
  ring

def eqCell : Cell V C ≃ V ⊕ Unit ⊕ C ⊕ C where
  toFun
    | .bit x0 => .inl x0
    | .guard => .inr (.inl ())
    | .light x0 => .inr (.inr (.inl x0))
    | .heavy x0 => .inr (.inr (.inr (x0)))
  invFun
    | .inl x0 => .bit x0
    | .inr (.inl ()) => .guard
    | .inr (.inr (.inl x0)) => .light x0
    | .inr (.inr (.inr (x0))) => .heavy x0
  left_inv := by intro x; cases x <;> rfl
  right_inv := by intro x; rcases x with x|⟨⟩|x|x <;> rfl

lemma cardCell : Fintype.card (Cell V C) = 1+Fintype.card V+2*Fintype.card C := by
  rw [Fintype.card_congr (eqCell V C)]
  simp
  ring

def eqRow : Row V C ≃ Cell V C ⊕ Unit ⊕ C where
  toFun
    | .pair x0 => .inl x0
    | .lock => .inr (.inl ())
    | .clause x0 => .inr (.inr (x0))
  invFun
    | .inl x0 => .pair x0
    | .inr (.inl ()) => .lock
    | .inr (.inr (x0)) => .clause x0
  left_inv := by intro x; cases x <;> rfl
  right_inv := by intro x; rcases x with x|⟨⟩|x <;> rfl

lemma cardRow : Fintype.card (Row V C) = Fintype.card (Cell V C)+1+Fintype.card C := by
  rw [Fintype.card_congr (eqRow V C)]
  simp
  ring



def vis (N h : ℕ) := 1+(N+2)*h
def clauses (N h : ℕ) := 2+N+5*(N+1)*h
def cells (N h : ℕ) := 1+(vis N h+N+h)+2*clauses N h
def steps (N h : ℕ) := 2*cells N h+1
def forms (N h : ℕ) := cells N h+1+clauses N h+vis N h

theorem letters : Fintype.card (Col U n) = steps (Fintype.card U) (n+1) := by
  simp [Col,Label,steps,cells,vis,clauses,cardCell,cardVar,cardIdx]
  ring

open SignedWalk.Circle.Radix
theorem counts (G : Inc U n) {o : ℕ → Col U n} (ho : Ordered (Fintype.card (Col U n)) o) :
    (Edge.enc G ho).m = steps (Fintype.card U) (n+1) ∧
    Size.Jn (Edge.enc G ho) = forms (Fintype.card U) (n+1) := by
  refine ⟨letters U n,?_⟩
  simp [Size.Jn,Code.core,Code.aux,Edge.enc,Code.make,forms,cells,vis,clauses,
    cardRow,cardCell,cardVar,cardIdx,cardVisible]

#print axioms letters
#print axioms counts
end
end Codes.Graph.Census
