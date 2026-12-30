import Fibre
import HullPoles
import BarsRigidity
namespace SignedWalk.Circle.Radix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

open Finset
def pole : State := turn (1/2)
lemma pole_x : pole.val.1 = -7/25 := by
  change (act (half (1/2)) (half (1/2))).val.1 = _
  norm_num [act,half]
lemma pole_y : pole.val.2 = 24/25 := by
  change (act (half (1/2)) (half (1/2))).val.2 = _
  norm_num [act,half]
lemma pole_pos : 0 < pole.val.2 := by rw [pole_y];norm_num
def mult (k : ℕ) := Hull.factor k (Hull.scaledPoles pole k 252)
lemma mult_pos (k : ℕ) : 0 < mult k :=
  Hull.concrete_factor_pos _ (by rw [pole_x];norm_num) pole_pos k
def volume (k m : ℕ) (p : ℕ → Bars.Vertex) (A B C D : Bars.Vertex) :=
  mult k * Input.area (fun i => (p i).1) m A.1 B.1 C.1 D.1
lemma adjacent (Y : Input) (j : ℕ) (hj : j < Y.m) :
      Y.model.budget j < 1/10000 := by
    have e := cost_mono Y.model (show j+1 ≤ Y.m by omega)
    rw [cost] at e
    have p := cost_mono Y.model (Nat.zero_le j)
    rw [cost] at p
    linarith [Y.small_cost]
theorem nondegenerate (I : Input) (i : ℕ) (hi : i < I.m) :
    0 < (I.rotations i).val.2 := by
  have v := adjacent I i hi
  change ds (I.rotations i) J < 1/10000 at v
  have e := square (I.rotations i).val J.val
  change ds (I.rotations i) J ^ 2 = ((I.rotations i).val.1-0)^2 +
    ((I.rotations i).val.2-1)^2 at e
  have a : 0 ≤ ds (I.rotations i) J := pos _ _
  nlinarith [sq_nonneg ((I.rotations i).val.1-0)]

namespace Code
variable {V C W : Type} [Fintype V] [Fintype C] (A : Code V C W)
theorem spatial_winners {q : ℝ} (h : A.Admissible q) (k : ℕ) (p : ℕ → Bars.Vertex)
    (U B D E : Bars.Vertex) :
    let I := A.book q h
    (Bars.Spatial pole k 1 I.rotations A.m p U B D E ∧
        mult (k+1) * Hull.T2 I.γ < volume (k+1) A.m p U B D E) ↔
      Bars.AllFlat k A.m p U B D E ∧
      ∃ x u v w z b, Bars.coded 1 I.rotations A.m (fun i => (p i).1) U.1 B.1 D.1 E.1 x u v w z ∧
      Input.ok U.1 B.1 D.1 E.1 ∧ Codes.Model A.φ b ∧
      (A.agrees x (Codes.pack A.φ b) ∨ A.agrees x (fun a => -Codes.pack A.φ b a)) := by
  dsimp only
  rw [Bars.spatial_iff pole pole_pos.ne' k (by norm_num),and_assoc,volume,
    mul_lt_mul_iff_right₀ (mult_pos (k+1))]
  exact and_congr_right (fun _ => A.encoded_winner h _ _ _ _ _ A.odd)
end Code

namespace Edge
open Codes.Graph
variable {U : Type} [Fintype U] {n m : ℕ} (G : Inc U n) {o : ℕ → Col U n} (perm : Codes.Ordered m o)
def enc (G : Inc U n) {o : ℕ → Col U n} (perm : Codes.Ordered m o) :=
  Code.make (formula G) Codes.Graph.view o perm

theorem graph_winners {q : ℝ} (h : (enc G perm).Admissible q) (k : ℕ)
    (p : ℕ → Bars.Vertex) (A B C D : Bars.Vertex) :
    let I := (enc G perm).book q h
    Bars.Spatial pole k 1 I.rotations m p A B C D ∧ mult (k+1) * Hull.T2 I.γ < volume (k+1) m p A B C D ↔
    Bars.AllFlat k m p A B C D ∧
    ∃ x u v w z e b, Bars.coded 1 I.rotations m (fun i => (p i).1) A.1 B.1 C.1 D.1 x u v w z ∧
      Input.ok A.1 B.1 C.1 D.1 ∧
      ((enc G perm).agrees x (word G e b) ∨ (enc G perm).agrees x (fun a => -word G e b a)) := by
  refine ((enc G perm).spatial_winners h k p A B C D).trans ?_
  apply and_congr_right;intro _
  constructor
  · rintro ⟨x,u,v,w,z,a,hs,ho,hm,hf⟩
    obtain ⟨e,b,rfl⟩ := (models_iff G a).mp hm
    exact ⟨x,u,v,w,z,e,b,hs,ho,hf⟩
  · rintro ⟨x,u,v,w,z,e,b,hs,ho,hf⟩
    exact ⟨x,u,v,w,z,assign G e b,hs,ho,assign_ok G e b,hf⟩

theorem graph_return {q : ℝ} (h : (enc G perm).Admissible q) (e : E n) (b : Bool)
    (x : Word) (hx : (enc G perm).agrees x (word G e b))
    {i j : ℕ} (hi : i < j) (hj : j ≤ m) :
    let M := ((enc G perm).book q h).model
    walk M x i = walk M x j ↔ Codes.restrict o i j = D G e := by
  have ne : ∃ a, Codes.restrict o i j a = true :=
    ⟨o i,(Codes.in_restrict perm hj i (lt_of_lt_of_le hi hj)).mpr ⟨le_rfl,hi⟩⟩
  exact ((enc G perm).physical_return h hx hi.le hj).trans (return_exact G e b [] _ ne)
#print axioms graph_winners
#print axioms graph_return
#print axioms nondegenerate
end Edge

end
end SignedWalk.Circle.Radix
