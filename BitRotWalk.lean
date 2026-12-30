/-
Uniform denominator for any signed subproduct, including every coded walk prefix.
A full row costs only eight powers across the entire selected subfamily.
-/
import BitRotCode

namespace SignedWalk.Circle.Radix.Size
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

open Finset
variable {V C W : Type} (A : Code V C W)

/-- Uniform for all subsets of the m columns with arbitrary signs. -/
def pathDen (p : ℕ) := (Dstar A ^ 2 + p ^ 2) ^ A.m *
  factors (1000000*(A.m+1)) (Jn A)

lemma path_bound (p : ℕ) (hp : p ≤ Dstar A) :
    pathDen A p ≤ 2^((61 + 4*A.m + 14*Jn A)*(A.m + 8*Jn A)) := by
  let b := 30 + 2*A.m + 7*Jn A
  let L : ℕ := 2^(1+2*b)
  have he : Dstar A ^ 2 + p ^ 2 ≤ L := pair_bits (star_bound A) (hp.trans (star_bound A))
  have hd : den A ≤ 2^b := (den_bound A).trans
    (Nat.pow_le_pow_right (by decide) (by unfold b; omega))
  have hf : factors (1000000*(A.m+1)) (Jn A) ≤ ∏ _j ∈ range (Jn A), L^8 := by
    refine prod_le_prod fun i hi => Nat.pow_le_pow_left ?_ 8
    have hi' : 1000000*(A.m+1)*128^i ≤ 2^b := (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by decide : 0 < (128:ℕ)) (mem_range.mp hi).le)).trans hd
    simpa using pair_bits hi' (Nat.succ_le_of_lt (by positivity : 0 < (2:ℕ)^b))
  rw [prod_const,card_range] at hf
  unfold pathDen
  rw [show 61+4*A.m+14*Jn A = 1+2*b by unfold b; omega,pow_mul,pow_add,pow_mul]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left he _) hf

lemma row_eight (I : Input) (x : Word) {u : Finset ℕ} (hu : u ⊆ range I.m) :
    ∀ n ∈ I.rows.map (test u x), n.natAbs ≤ 8 := by
  intro n hn
  have he : (n.natAbs:ℝ) ≤ ((8:ℕ):ℝ) := by
    simpa only [Nat.cast_ofNat] using I.read_bound x hu n hn
  exact Nat.cast_le.mp he

theorem signed_root (p : ℕ) (hq : A.Admissible ((p:ℝ)/(Dstar A:ℝ)))
    (x : Word) {u : Finset ℕ} (hu : u ⊆ range A.m) :
    Root (pathDen A p) (∏ i ∈ u, sense ((A.book _ hq).rotations i) (x i)) := by
  let I := A.book _ hq
  let q := (p:ℝ)/(Dstar A:ℝ)
  have hc : (sigma u x).natAbs ≤ A.m := by exact_mod_cast count_bound hu x
  have hs : Root ((Dstar A ^ 2 + p ^ 2) ^ A.m) ((turn q) ^ (sigma u x)) :=
    ⟨(Radix.half q) ^ (sigma u x), (half_coords p (star_positive A hq)).bounded hc,
      mul_zpow _ _ _⟩
  have h := step_root (D:=1000000*(A.m+1)) hs (by positivity) (row_eight I x hu)
  rw [List.length_map] at h
  change Root (pathDen A p) (∏ i ∈ u, sense (letter A.s (J * offset q) I.rows i) (x i))
  rw [collect,IntegerBars.initial,show A.s = 1/((1000000*(A.m+1):ℕ):ℝ) from by simp [Code.s]]
  exact h

theorem prefix_coordinates (p : ℕ) (hq : A.Admissible ((p:ℝ)/(Dstar A:ℝ)))
    (x : Word) {n : ℕ} (hn : n ≤ A.m) :
    Coords (pathDen A p ^ 2) (walk (A.book _ hq).model x n) := by
  rw [Input.model,product_walk]
  obtain ⟨z,hz,h⟩ := signed_root A p hq x (range_mono hn)
  rw [h,pow_two]
  exact hz.mul hz

#print axioms path_bound
#print axioms signed_root
#print axioms prefix_coordinates

end
end SignedWalk.Circle.Radix.Size

