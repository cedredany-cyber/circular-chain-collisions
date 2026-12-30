import Hull
/-!
Laplace expansion along the first row, starting with positive sign.
Plane coordinates and the two boundary vertices come first, and
pole coordinates and pole vertices use the same reversed order.
Only the initial square block is read by the determinant.
-/
namespace SignedWalk.Circle.Hull
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
abbrev Vec := ℕ → ℝ
abbrev Matrix := ℕ → Vec

def alt : ℕ → Vec → ℝ
  | 0, _ => 0
  | n+1, f => f 0 - alt n (fun j => f (j+1))
def minor (M : Matrix) (j : ℕ) : Matrix := fun r c =>
  M (r+1) (if c < j then c else c+1)
def lap : ℕ → Matrix → ℝ
  | 0, _ => 1
  | n+1, M => alt (n+1) (fun j => M 0 j * lap n (minor M j))

theorem alt_zero (n : ℕ) (f : Vec) (h : ∀ j, f j = 0) : alt n f = 0 := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => rw [alt, h, ih _ (fun j => h (j+1)), sub_zero]

theorem alt_scale (n : ℕ) (f : Vec) (x : ℝ) :
    alt n (fun j => x*f j) = x*alt n f := by
  induction n generalizing f with
  | zero => simp [alt]
  | succ n ih =>
    rw [alt,alt,ih (fun j => f (j+1))]
    ring

theorem lap_scale (n : ℕ) (M : Matrix) (x : ℝ) :
    lap n (fun i j => x*M i j) = x^n * lap n M := by
  induction n generalizing M with
  | zero => simp [lap]
  | succ n ih =>
    rw [lap, lap, ← alt_scale]
    congr 1
    funext j
    change x * M 0 j * lap n (fun i k => x * minor M j i k) = _
    rw [ih,pow_succ]
    ring

theorem lap_one (n : ℕ) (M : Matrix) (z : ∀ j, M 0 (j+1)=0) :
    lap (n+1) M = M 0 0 * lap n (minor M 0) := by
  rw [lap,alt]
  simp only [z,zero_mul]
  rw [alt_zero _ _ (by intro j; rfl),sub_zero]

theorem lap_two (n : ℕ) (M : Matrix)
    (z : ∀ j, M 0 (j+2)=0) (w : ∀ j, M 1 (j+2)=0) :
    lap (n+2) M = (M 0 0 * M 1 1 - M 0 1 * M 1 0) *
        lap n (fun i j => M (i+2) (j+2)) := by
  have p : ∀ j, minor M 0 0 (j+1)=0 := by
    intro j
    simpa [minor] using w j
  have q : ∀ j, minor M 1 0 (j+1)=0 := by
    intro j
    simpa [minor] using w j
  have r : minor (minor M 0) 0 = fun i j => M (i+2) (j+2) := by
    funext i j; simp [minor]
  have t : minor (minor M 1) 0 = fun i j => M (i+2) (j+2) := by
    funext i j; simp [minor]
  rw [lap,alt,alt]
  have nil : alt n (fun j => M 0 (j+2) * lap (n+1) (minor M (j+2))) = 0 :=
    alt_zero _ _ (by intro j;rw [z,zero_mul])
  rw [nil,sub_zero,lap_one _ _ p,lap_one _ _ q,r,t]
  norm_num [minor]
  ring

def poles (k : ℕ) (P : ℕ → Vec) : Matrix :=
  fun i j => P (k-j) (k-1-i) - P 0 (k-1-i)

def joined (k : ℕ) (P : ℕ → Vec) (p q : Plane) : Matrix
  | 0,0 => p.1
  | 0,1 => q.1
  | 0,_+2 => 0
  | 1,0 => p.2
  | 1,1 => q.2
  | 1,_+2 => 0
  | i+2,0 => -P 0 (k-1-i)
  | i+2,1 => -P 0 (k-1-i)
  | i+2,j+2 => poles k P i j

theorem joined_det (k : ℕ) (P : ℕ → Vec) (p q : Plane) :
    lap (k+2) (joined k P p q) = det (0,0) p q * lap k (poles k P) := by
  rw [lap_two k _ (by intro j;rfl) (by intro j;rfl)]
  simp [joined,det,mul_comm]

def fac : ℕ → ℝ
  | 0 => 1
  | n+1 => (n+1:ℝ) * fac n

theorem fac_pos (k : ℕ) : 0 < fac k := by
  induction k with
  | zero => norm_num [fac]
  | succ k ih =>
    rw [fac]
    exact mul_pos (by linarith [Nat.cast_nonneg (α:=ℝ) k]) ih

def binom2 (k : ℕ) : ℝ := ((k:ℝ)+2)*(k+1)/2
def poleVolume (k : ℕ) (P : ℕ → Vec) := |lap k (poles k P)|/fac k
def factor (k : ℕ) (P : ℕ → Vec) := poleVolume k P / binom2 k

theorem fac_step (k : ℕ) : fac (k+2) = fac k * (2*binom2 k) := by
  rw [fac,fac,Nat.cast_succ]
  unfold binom2
  ring

theorem factor_two (P : ℕ → Vec) : factor 0 P = 1 := by
  norm_num [factor,poleVolume,binom2,lap,fac]

theorem factor_pos (k : ℕ) (P : ℕ → Vec) (nd : lap k (poles k P) ≠ 0) :
    0 < factor k P := by
  apply div_pos (div_pos (abs_pos.mpr nd) (fac_pos k))
  have p := Nat.cast_nonneg (α:=ℝ) k
  exact div_pos (mul_pos (by linarith) (by linarith)) (by norm_num)

theorem joined_simplex (k : ℕ) (P : ℕ → Vec) (p q : Plane) :
    |lap (k+2) (joined k P p q)|/fac (k+2) =
      factor k P * (|det (0,0) p q|/2) := by
  rw [joined_det,abs_mul,fac_step]
  unfold factor poleVolume
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

abbrev Fan := List (Plane × Plane)
def fanArea : Fan → ℝ
 | [] => 0
 | (p,q)::ps => |det (0,0) p q|/2 + fanArea ps
def fanVol (k : ℕ) (P : ℕ → Vec) : Fan → ℝ
 | [] => 0
 | (p,q)::ps => |lap (k+2) (joined k P p q)|/fac (k+2) + fanVol k P ps

theorem fan_factor (k : ℕ) (P : ℕ → Vec) (f : Fan) :
    fanVol k P f = factor k P * fanArea f := by
  induction f with
  | nil => simp [fanVol,fanArea]
  | cons a t ih => rcases a with ⟨p,q⟩; rw [fanVol,fanArea,joined_simplex,ih,mul_add]

theorem factor_selection (k : ℕ) (P : ℕ → Vec) (nd : lap k (poles k P) ≠ 0)
    {A B C X Y z γ : ℝ} {V : Plane → Prop}
    (ha : |A| = a) (hb : |B| = b) (hc : |C| = c)
    (xd : |X| ≤ 1) (height : |Y| = b*z) (high : b-1 < b*z) (up : z ≤ 1)
    (vs : ∀ p, V p → strip p) (small : b*γ^2 < 8) :
    factor k P * T2 γ < factor k P * area (vertices A B C X Y V) ↔
      favourable A B C Y ∧ 1-γ^2/8 < z := by
  rw [mul_lt_mul_iff_right₀ (factor_pos k P nd)]
  exact selection ha hb hc xd height high up vs small

#print axioms lap_scale
#print axioms joined_det
#print axioms joined_simplex
#print axioms fan_factor
#print axioms factor_selection
end
end SignedWalk.Circle.Hull
