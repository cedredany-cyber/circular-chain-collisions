import Coordinates
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

namespace SignedWalk.Circle.Hull
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

theorem det_matrix (n : ℕ) (M : Matrix) : (matrix n M).det = lap n M := by
  induction n generalizing M with
  | zero => simp [lap]
  | succ n ih =>
    rw [_root_.Matrix.det_succ_row_zero,lap,alt_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [matrix_minor,ih,matrix_read,Fin.val_zero]
    ring

theorem det_joined (k : ℕ) (P : ℕ → Vec) (p q : Plane) :
    (matrix (k+2) (joined k P p q)).det =
      det (0,0) p q * (matrix k (poles k P)).det := by
  rw [det_matrix,det_matrix,joined_det]

theorem det_simplex (k : ℕ) (P : ℕ → Vec) (p q : Plane) :
    |(matrix (k+2) (joined k P p q)).det| / ((k+2).factorial : ℝ) =
    factor k P * (|det (0,0) p q|/2) := by
  rw [det_matrix,← fac_factorial,joined_simplex]

#print axioms det_matrix
#print axioms det_joined
#print axioms det_simplex
end
end SignedWalk.Circle.Hull
