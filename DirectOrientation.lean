/-
Orientation sign of affine Householder motions via the determinant.
-/
import DirectBase
import Mathlib.LinearAlgebra.Determinant

namespace SignedWalk.Circle.Direct
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
variable {k : ℕ}

def lin (u : Space k) : Space k →ₗ[ℝ] Space k where
  toFun := reflect u
  map_add' x y := by
    simp only [reflect,addL,mul_add,add_div,add_smul]
    abel
  map_smul' a x := by
    change reflect u (a • x) = a • reflect u x
    rw [reflect,smulL,mul_left_comm,mul_div_assoc,reflect,smul_sub,smul_smul]

def ex : Space k := ((1,0),0)
def ey : Space k := ((0,1),0)
lemma extend_zero (i : ℕ) : extend (0 : Fin k → ℝ) i = 0 := by
  by_cases h : i<k <;> simp [extend,h]
@[simp] lemma dot_zero_right (x : Bars.Vec) (n : ℕ) :
    Bars.dot n x (extend (0 : Fin k → ℝ)) = 0 := by
  rw [Bars.dot_symm]
  exact Bars.dot_zero _ _ (fun i _ => extend_zero i)

@[simp] theorem ip_ex (x : Space k) : ip x ex = x.1.1 := by simp [ip,ex]
@[simp] theorem ip_ey (x : Space k) : ip x ey = x.1.2 := by simp [ip,ey]

lemma lin_ex (x : Space k) : reflect ex x = ((-x.1.1,x.1.2),x.2) := by
  rw [reflect,ip_ex,ip_ex]
  apply Prod.ext
  · apply Prod.ext <;> simp [ex]; ring
  · simp [ex]

lemma det_ex : LinearMap.det (lin (ex : Space k)) = -1 := by
  have he : lin (ex : Space k) =
      LinearMap.prodMap
        (LinearMap.prodMap ((-1:ℝ) • (LinearMap.id : ℝ →ₗ[ℝ] ℝ)) LinearMap.id)
        LinearMap.id := by
    apply LinearMap.ext
    intro x
    change reflect ex x = _
    rw [lin_ex]
    simp [LinearMap.prodMap_apply]
  rw [he,LinearMap.det_prodMap,LinearMap.det_prodMap,LinearMap.det_smul,Module.finrank_self]
  simp

lemma refl_scale (r : ℝ) (hr : r ≠ 0) {u : Space k} (hu : u ≠ 0) :
    lin (r • u) = lin u := by
  apply LinearMap.ext
  intro x
  change reflect (r • u) x = reflect u x
  rw [reflect,reflect,smulR,smulL,smulR,smul_smul]
  have h := ip_ne hu
  congr 2
  field_simp

lemma reflection_swap {u v : Space k} (hn : u ≠ v) (he : ip u u = ip v v) :
    reflect (u-v) u = v := by
  have hh : 2*ip u (u-v) = ip (u-v) (u-v) := by
    rw [subL,subR,subR,comm v u];linarith
  rw [reflect,hh,div_self (ip_ne (sub_ne_zero.mpr hn)),one_smul]
  abel

lemma det_swap {u v : Space k} (he : ip u u = ip v v) :
    LinearMap.det (lin u) = LinearMap.det (lin v) := by
  by_cases hn : u=v
  · rw [hn]
  let w := u-v
  have hw : w≠0 := sub_ne_zero.mpr hn
  have hu : lin w u = v := reflection_swap hn he
  have hcomm : (lin w).comp (lin u) = (lin v).comp (lin w) := by
    rw [← hu]
    apply LinearMap.ext
    intro x
    rw [LinearMap.comp_apply,LinearMap.comp_apply]
    change lin w (x - (2*ip x u/ip u u) • u) = reflect (reflect w u) (reflect w x)
    rw [map_sub,map_smul]
    conv_rhs => rw [reflect,reflect_ip hw,reflect_ip hw]
    rfl
  have hinv : (lin w).comp (lin w) = LinearMap.id := by
    apply LinearMap.ext
    exact reflect_cancel hw
  have hi := congrArg LinearMap.det hinv
  rw [LinearMap.det_comp,LinearMap.det_id] at hi
  have hm := congrArg LinearMap.det hcomm
  rw [LinearMap.det_comp,LinearMap.det_comp,mul_comm (LinearMap.det (lin v))] at hm
  exact mul_left_cancel₀ (by intro h;rw [h,zero_mul] at hi;exact zero_ne_one hi) hm

theorem det_reflect {u : Space k} (hu : u≠0) : LinearMap.det (lin u) = -1 := by
  have hp : 0 ≤ ip u u := by
    unfold ip
    exact add_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (Bars.dot_pos _ _)
  let r := Real.sqrt (ip u u)
  have he : ip u u = ip (r • (ex : Space k)) (r • ex) := by
    rw [smulL,smulR,ip_ex,show (ex : Space k).1.1 = 1 from rfl,mul_one,← pow_two]
    exact (Real.sq_sqrt hp).symm
  have hx : (ex : Space k) ≠ 0 := by intro h;have hh := congrArg (fun z : Space k => z.1.1) h;exact one_ne_zero hh
  have hr : r≠0 := (Real.sqrt_pos.mpr (lt_of_le_of_ne hp (ip_ne hu).symm)).ne'
  rw [det_swap he,refl_scale r hr hx,det_ex]

/-- The linear determinant criterion for direct Euclidean isometries. -/
def proper (f : Space k → Space k) : Prop :=
  (∀ x y, sd (f x) (f y) = sd x y) ∧
  ∃ L : Space k →ₗ[ℝ] Space k, LinearMap.det L = 1 ∧ ∀ x, f x = L x + f 0

variable {s : ℝ} {f : Space k → Space k}
lemma Signed.linear (h : Signed s f) :
    ∃ L : Space k →ₗ[ℝ] Space k, LinearMap.det L = s ∧ ∀ x, f x = L x + f 0 := by
  induction h with
  | translate t => exact ⟨LinearMap.id,LinearMap.det_id,by simp⟩
  | mirror u h =>
    refine ⟨lin u,det_reflect h,?_⟩
    intro x
    change lin u x = lin u x + lin u 0
    rw [map_zero,add_zero]
  | @comp a b u v _ _ hu hv =>
    obtain ⟨L,hl,hf⟩ := hu
    obtain ⟨M,hm,hg⟩ := hv
    refine ⟨L.comp M,by rw [LinearMap.det_comp,hl,hm],?_⟩
    intro x
    dsimp only
    rw [hf (v x),hg x,hf (v 0),map_add,LinearMap.comp_apply,add_assoc]

lemma Signed.proper (h : Signed 1 f) : proper f := ⟨h.metric,h.linear⟩

lemma Signed.determined {t : ℝ} (h : Signed s f) (h' : Signed t f) : s=t := by
  obtain ⟨L,hl,hf⟩ := h.linear
  obtain ⟨M,hm,hg⟩ := h'.linear
  have he : L = M := LinearMap.ext (fun x => add_right_cancel ((hf x).symm.trans (hg x)))
  rw [← hl,← hm,he]

theorem proper.comp {g : Space k → Space k} (h : proper f) (j : proper g) :
    proper (fun x => f (g x)) := by
  obtain ⟨hf,L,hl,lf⟩ := h
  obtain ⟨hg,M,hm,lg⟩ := j
  refine ⟨fun x y => by rw [hf,hg], L.comp M,by rw [LinearMap.det_comp,hl,hm,one_mul],?_⟩
  intro x
  dsimp only
  rw [lf (g x),lg x,lf (g 0),map_add,LinearMap.comp_apply,add_assoc]

lemma proper.det {f : Space k → Space k} (h : proper f) (hf : Signed s f) : s=1 := by
  obtain ⟨_,L,hl,lf⟩ := h
  obtain ⟨M,hm,lg⟩ := hf.linear
  have he : M = L := LinearMap.ext (fun x => add_right_cancel ((lg x).symm.trans (lf x)))
  rw [← hm,he,hl]

#print axioms det_reflect
#print axioms Signed.linear
end
end SignedWalk.Circle.Direct
