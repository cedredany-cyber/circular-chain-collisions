import SerialTable
import DTree

/-!
The bar table uses DTree's public numbering, so the first pole has
index 0 and the named vertices, including both endpoints of every movable
bar, can be identified without a separate permutation dictionary.
-/
namespace SignedWalk.Circle.Radix.Serial
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
open scoped Classical

variable {k m Q ℓ t : ℕ}

def endpoints (k m : ℕ) (e : DTree.Bar k m) : Fin (k+m+6) × Fin (k+m+6) :=
  (DTree.order k m e.val.1,DTree.order k m e.val.2)

lemma endpoint_inj (k m : ℕ) : Function.Injective (endpoints k m) := by
  intro e f h
  exact Subtype.ext (Prod.ext ((DTree.order k m).injective (congrArg Prod.fst h))
    ((DTree.order k m).injective (congrArg Prod.snd h)))

/-- For each destination, slots 0,...,k are reserved for the poles.
Only the parent in the tree can occupy slot k+1. -/
def slot : DTree.Node k m → Fin (k+2)
  | .inl i => i.castSucc
  | .inr _ => Fin.last _

lemma slot_unique {x x' y : DTree.Node k m}
    (h : DTree.Oriented x y) (h' : DTree.Oriented x' y) (hs : slot x = slot x') :
    x = x' := by
  rcases x with i|u <;> rcases x' with j|v
  · exact congrArg Sum.inl (Fin.ext (congrArg (@Fin.val (k+2)) hs))
  · have t : i.val = k+1 := congrArg Fin.val hs
    omega
  · have t : k+1 = j.val := congrArg Fin.val hs
    omega
  · rcases y with a|b
    · exact False.elim h
    · exact congrArg Sum.inr (h.2.trans h'.2.symm)

def slots (k m : ℕ) (e : DTree.Bar k m) : Fin (k+2) × Fin (k+m+6) :=
  (slot e.val.1,DTree.order k m e.val.2)

theorem slots_inj (k m : ℕ) : Function.Injective (slots k m) := by
  rintro ⟨⟨x,y⟩,h⟩ ⟨⟨x',y'⟩,h'⟩ he
  have eq : y=y' := (DTree.order k m).injective (congrArg Prod.snd he)
  subst y'
  exact Subtype.ext (Prod.ext (slot_unique h h' (congrArg Prod.fst he)) rfl)

def count (k m : ℕ) := Fintype.card (DTree.Bar k m)
def enum (k m : ℕ) : Fin (count k m) ≃ DTree.Bar k m :=
  (Fintype.equivFin _).symm

theorem count_le (k m : ℕ) : count k m ≤ (k+2)*(k+m+6) := by
  have h := Fintype.card_le_of_injective (slots k m) (slots_inj k m)
  simpa only [count,Fintype.card_prod,Fintype.card_fin] using h

def weights (I : Input) (k Q : ℕ) : DTree.Bar k I.m → ℝ :=
  DTree.length Q I.rotations
def number (I : Input) (k Q : ℕ) : ℝ := (Q:ℝ)^(k+2)*IntegerBars.threshold I k

def graph (I : Input) (k Q : ℕ) : Packet :=
  packet k I.m Q (number I k Q) (endpoints k I.m) (weights I k Q) (enum k I.m)

def Correct (I : Input) (k Q : ℕ) (T : ℝ) :=
  Exact k I.m Q T (endpoints k I.m) (weights I k Q) (count k I.m)

def graphCost (k m ℓ t : ℕ) :=
  budget (k+2) (k+m+6) m ((k+2)*(k+m+6)) ℓ t

theorem weights_fit {I : Input} (h : Size.FitsAll I k Q ℓ t) :
    ∀ i, Size.Fits (ℓ+t+1) (weights I k Q i) :=
  DTree.length_spec (I:=I) h.1 h.2.1 h.2.2.1

theorem graph_correct {I : Input} (h : Size.FitsAll I k Q ℓ t) :
    Correct I k Q (number I k Q) (graph I k Q) :=
  packet_exact k I.m Q _ _ _ h.2.2.2 (weights_fit h) (endpoint_inj k I.m)

theorem graph_bound {I : Input} (h : Size.FitsAll I k Q ℓ t) (hu : Q ≤ 2^ℓ) :
    (encode (graph I k Q)).length ≤ graphCost k I.m ℓ t :=
  packet_bound k I.m Q _ _ _ hu h.2.2.2 (weights_fit h) (count_le k I.m)

#print axioms count_le
#print axioms graph_correct
#print axioms graph_bound

end
end SignedWalk.Circle.Radix.Serial

