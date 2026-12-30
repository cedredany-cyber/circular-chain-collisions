import HullScale
import Mathlib.LinearAlgebra.Matrix.ToLin
/-!
The first two coordinates are the plane. The pole coordinates follow in
reverse order, matching the Laplace expansion in HullLift. Projection
ignores unused entries of the infinite coordinate sequences.
-/
namespace SignedWalk.Circle.Hull
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

def coordAt (k : ℕ) (p : Plane) (v : Vec) : ℕ → ℝ
  | 0 => p.1
  | 1 => p.2
  | i+2 => v (k-1-i)
def coord (k : ℕ) (p : Plane) (v : Vec) : Fin (k+2) → ℝ :=
  fun i => coordAt k p v i.val
def spatialSet (k : ℕ) (T : Plane → Vec → Prop) : Set (Fin (k+2) → ℝ) :=
  {z | ∃ p v, T p v ∧ coord k p v=z}
def matrix (n : ℕ) (M : Matrix) : _root_.Matrix (Fin n) (Fin n) ℝ :=
  _root_.Matrix.of fun i j => M i.val j.val

@[simp] theorem coord_zero (k : ℕ) (p : Plane) (v : Vec) : coord k p v 0=p.1 := rfl
@[simp] theorem coord_one (k : ℕ) (p : Plane) (v : Vec) : coord k p v 1=p.2 := rfl
@[simp] theorem matrix_read (n : ℕ) (M : Matrix) (i j : Fin n) :
    matrix n M i j = M i.val j.val := rfl

theorem same_point {k : ℕ} {p q : Plane} {v w : Vec} (e : coord k p v=coord k q w) :
    p=q := Prod.ext (congrFun e 0) (congrFun e 1)

theorem coord_mix (k : ℕ) (p q : Plane) (v w : Vec) (a b : ℝ) (ab : a+b=1) :
    coord k (blend b p q) (vmix b v w) =
      a • coord k p v + b • coord k q w := by
  ext ⟨i,hi⟩
  have ha : a=1-b := by linarith
  subst a
  rcases i with _|_|i <;> rfl

theorem coord_scale (k : ℕ) (p : Plane) (v : Vec) (a : ℝ) :
    coord k (contract a p) (contractV a v) = a • coord k p v := by
  ext ⟨i,hi⟩
  rcases i with _|_|i <;> rfl

theorem spatial_mono {k : ℕ} {T U : Plane → Vec → Prop}
    (h : ∀ p v, T p v → U p v) : spatialSet k T ⊆ spatialSet k U := by
  rintro _ ⟨p,v,t,rfl⟩
  exact ⟨p,v,h _ _ t,rfl⟩

theorem spatial_or (k : ℕ) (T U : Plane → Vec → Prop) :
    spatialSet k (fun p v => T p v ∨ U p v) = spatialSet k T ∪ spatialSet k U := by
  ext x
  constructor
  · rintro ⟨p,v,h|h,rfl⟩
    · exact .inl ⟨p,v,h,rfl⟩
    · exact .inr ⟨p,v,h,rfl⟩
  · rintro (⟨p,v,h,rfl⟩|⟨p,v,h,rfl⟩)
    · exact ⟨p,v,.inl h,rfl⟩
    · exact ⟨p,v,.inr h,rfl⟩

/-- The submatrix retained after deleting row 0 and column j. -/
theorem matrix_minor (n : ℕ) (M : Matrix) (j : Fin (n+1)) :
    (matrix (n+1) M).submatrix Fin.succ j.succAbove = matrix n (minor M j.val) := by
  ext i l
  rw [_root_.Matrix.submatrix_apply,matrix_read,matrix_read]
  by_cases h : l.castSucc < j
  · rw [Fin.succAbove_of_castSucc_lt _ _ h]
    change M (i.val+1) l.val = M (i.val+1) (if l.val < j.val then l.val else l.val+1)
    rw [ite_eq_left (show l.val<j.val from h)]
  · rw [Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt h)]
    change M (i.val+1) (l.val+1) = M (i.val+1) (if l.val < j.val then l.val else l.val+1)
    rw [ite_eq_right (show ¬ l.val<j.val from h)]

theorem alt_sum (n : ℕ) (f : Vec) :
    alt n f = ∑ j : Fin n, (-1:ℝ)^j.val * f j.val := by
  induction n generalizing f with
  | zero => simp [alt]
  | succ n ih =>
    rw [alt,ih,Fin.sum_univ_succ]
    simp only [Fin.val_zero,Fin.val_succ,pow_zero,one_mul,pow_succ,mul_neg_one,
      neg_mul,Finset.sum_neg_distrib,sub_eq_add_neg]

theorem fac_factorial (n : ℕ) : fac n = (n.factorial:ℝ) := by
  induction n with
  | zero => simp [fac]
  | succ n ih => rw [fac,ih,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]


def coordVertices (k : ℕ) (P : Vec → Prop) (S : Plane → Prop) :
    Set (Fin (k+2) → ℝ) :=
  {z | (∃ p, S p ∧ coord k p noVec=z) ∨ ∃ v, P v ∧ coord k noPoint v=z}

def stdPts (d : ℕ) : Set (Fin d → ℝ) :=
  insert 0 (Set.range fun j : Fin d => Pi.single j (1:ℝ))

theorem stdPts_finite (d : ℕ) : (stdPts d).Finite :=
  (Set.finite_range _).insert _

def translateMul {d : ℕ} (a : Fin d → ℝ)
    (A : _root_.Matrix (Fin d) (Fin d) ℝ) (z : Fin d → ℝ) := a + A.mulVec z

theorem translate_mix {d : ℕ} (a : Fin d → ℝ)
    (A : _root_.Matrix (Fin d) (Fin d) ℝ) (z w : Fin d → ℝ)
    (x y : ℝ) (h : x+y=1) :
    translateMul a A (x • z + y • w) = x • translateMul a A z + y • translateMul a A w := by
  unfold translateMul
  rw [_root_.Matrix.mulVec_add,_root_.Matrix.mulVec_smul,_root_.Matrix.mulVec_smul,
      smul_add,smul_add,add_add_add_comm (x • a),← add_smul,h,one_smul]

def affineJoined (k : ℕ) (P : ℕ → Vec) (p q : Plane) :=
  translateMul (coord k noPoint (P 0)) (matrix (k+2) (joined k P p q))

def jj (k : ℕ) (P : ℕ → Vec) (p q : Plane) : ℕ → Fin (k+2) → ℝ
  | 0 => coord k p noVec
  | 1 => coord k q noVec
  | j+2 => coord k noPoint (P (k-j))

theorem at_origin (k : ℕ) (P : ℕ → Vec) (p q : Plane) :
    affineJoined k P p q 0 = coord k noPoint (P 0) := by
  simp [affineJoined,translateMul]

theorem at_basis (k : ℕ) (P : ℕ → Vec) (p q : Plane) (j : Fin (k+2)) :
    affineJoined k P p q (Pi.single j 1) = jj k P p q j.val := by
  unfold affineJoined translateMul
  rw [_root_.Matrix.mulVec_single_one]
  ext ⟨i,hi⟩
  rw [Pi.add_apply]
  change coordAt k noPoint (P 0) i + joined k P p q i j.val =
    jj k P p q j.val ⟨i,hi⟩
  obtain ⟨j,hj⟩ := j
  rcases i with _|_|i <;> rcases j with _|_|j <;>
    simp [coord,jj,coordAt,joined,poles,noVec,noPoint]

theorem vertices_image (k : ℕ) (P : ℕ → Vec) (p q : Plane) :
    coordVertices k (poleSet k P) (fun z => z=p ∨ z=q) =
      affineJoined k P p q '' stdPts (k+2) := by
  ext x
  constructor
  · rintro (⟨r,h,rfl⟩|⟨v,h,rfl⟩)
    · rcases h with rfl|rfl
      · exact ⟨_,.inr ⟨0,rfl⟩,at_basis _ _ _ _ 0⟩
      · exact ⟨_,.inr ⟨1,rfl⟩,at_basis _ _ _ _ 1⟩
    · obtain ⟨i,hi,rfl⟩ := h
      by_cases iz : i=0
      · subst i
        exact ⟨0,.inl rfl,at_origin _ _ _ _⟩
      let j : Fin (k+2) := ⟨k-i+2,by omega⟩
      refine ⟨_,.inr ⟨j,rfl⟩,?_⟩
      rw [at_basis]
      change coord k noPoint (P (k-(k-i))) = _
      rw [show k-(k-i)=i by omega]
  · rintro ⟨z,h,rfl⟩
    rcases h with h|⟨j,rfl⟩
    · rw [show z=0 from h,at_origin]
      exact .inr ⟨_,⟨0,Nat.zero_le k,rfl⟩,rfl⟩
    · rw [at_basis]
      obtain ⟨j,hj⟩ := j
      rcases j with _|_|j
      · exact .inl ⟨p,.inl rfl,rfl⟩
      · exact .inl ⟨q,.inr rfl,rfl⟩
      · exact .inr ⟨P (k-j),⟨k-j,Nat.sub_le _ _,rfl⟩,rfl⟩

#print axioms coord_mix
#print axioms same_point
#print axioms coord_scale
#print axioms spatial_or
#print axioms vertices_image
#print axioms translate_mix
#print axioms matrix_minor
#print axioms alt_sum
#print axioms fac_factorial
end
end SignedWalk.Circle.Hull
