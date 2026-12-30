import DTreeConstruction

/-!
Count all bars without multiplicity by grouping them according to their
later endpoint. This also covers m=0 and the planar case k=0.
-/
namespace SignedWalk.Circle.Radix.DTree
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
open Physical
open scoped Classical
variable {k m : ℕ}

abbrev Incoming (y : Node k m) := {x : Node k m // Oriented x y}

def byHead (k m : ℕ) : Bar k m ≃ (Σ y : Node k m, Incoming y) where
  toFun e := ⟨e.val.2, e.val.1, e.property⟩
  invFun e := ⟨(e.2.val, e.1),e.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

def incomingPole (m : ℕ) (j : Fin (k+1)) :
    Fin j.val ≃ Incoming (m:=m) (.inl j) where
  toFun i := ⟨.inl ⟨i.val,by omega⟩,i.isLt⟩
  invFun e := by
    rcases e with ⟨i|v,h⟩
    · exact ⟨i.val,h⟩
    · exact False.elim h
  left_inv _ := rfl
  right_inv e := by
    rcases e with ⟨i|v,h⟩
    · rfl
    · exact False.elim h

lemma card_incoming_pole (m : ℕ) (j : Fin (k+1)) :
    Fintype.card (Incoming (m:=m) (.inl j)) = j.val := by
  rw [← Fintype.card_congr (incomingPole m j),Fintype.card_fin]

lemma card_incoming_point (k : ℕ) (u : Ix m) :
    Fintype.card (Incoming (k:=k) (.inr u)) + (if u = root m then 1 else 0) = k+2 := by
  rw [Fintype.card_subtype]
  by_cases hu : u = root m
  · have hs : Finset.univ.filter (fun x : Node k m => Oriented x (.inr u)) =
        poles k m := by
      ext x
      cases x <;> simp [poles,Oriented,hu]
    rw [hs,ite_eq_left hu,poles,Finset.card_image_of_injective _ Sum.inl_injective,
      Finset.card_univ,Fintype.card_fin]
  · have hs : Finset.univ.filter (fun x : Node k m => Oriented x (.inr u)) =
        support k (parent u) := by
      ext x
      cases x <;> simp [support,poles,Oriented,hu]
    rw [hs,ite_eq_right hu,card_support,Nat.add_zero]

lemma incoming_tree_sum (k m : ℕ) :
    (∑ u : Ix m, Fintype.card (Incoming (k:=k) (.inr u))) + 1 = (m+5)*(k+2) := by
  have hh := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ)
    (rfl : (Finset.univ : Finset (Ix m)) = _) (fun u _ => card_incoming_point k u)
  rw [Finset.sum_add_distrib,Finset.sum_ite_eq',ite_eq_left (Finset.mem_univ _),
    Finset.sum_const,Finset.card_univ,smul_eq_mul] at hh
  have he : Fintype.card (Ix m) = m+5 := by
    simp only [Ix,Fintype.card_sum,Fintype.card_fin]
  rwa [he] at hh

theorem card_bar (k m : ℕ) [Fintype (Bar k m)] :
    Fintype.card (Bar k m) = (k+2)*(k+m+6) - (k+3).choose 2 := by
  have hp : (∑ i : Fin (k+1), Fintype.card (Incoming (m:=m) (.inl i))) =
      (k+1).choose 2 := by
    simp_rw [card_incoming_pole]
    exact (Fin.sum_univ_eq_sum_range (fun i => i) (k+1)).trans
      ((Finset.sum_range_id _).trans (Nat.choose_two_right _).symm)
  rw [Fintype.card_congr (byHead k m),Fintype.card_sigma,Fintype.sum_sum_type,hp]
  apply Nat.eq_sub_of_add_eq
  have hs := incoming_tree_sum k m
  have hc : (k+3).choose 2 = k+2+(k+1+(k+1).choose 2) := by
    rw [Nat.choose_succ_succ (k+2) 1,Nat.choose_succ_succ (k+1) 1,
      Nat.choose_one_right,Nat.choose_one_right]
  have h2 (n : ℕ) : (n+1).choose 2 * 2 = (n+1)*n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Nat.choose_succ_succ (n+1) 1,Nat.choose_one_right]
      nlinarith only [ih]
  rw [hc]
  nlinarith only [hs,h2 k]

#print axioms card_bar
end
end SignedWalk.Circle.Radix.DTree

