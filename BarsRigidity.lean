/-
Infinitesimal rigidity with poles and V₀ fixed. All equations here are
first variations of squared distances divided by two.
-/
import Bars

namespace SignedWalk.Circle.Bars
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

def det (p q : Plane) := p.1*q.2 - p.2*q.1
def tangent (p u : Plane) : Prop := p.1*u.1+p.2*u.2 = 0
def flex (p q u v : Plane) : Prop :=
  (p.1-q.1)*(u.1-v.1) + (p.2-q.2)*(u.2-v.2) = 0

theorem det_rot {R S : ℝ} (hR : 0 < R) (hS : 0 < S) (x t : State)
    (ht : t.val.2 ≠ 0) (u : Bool) :
    det (embed R x) (embed S (act (sense t u) x)) ≠ 0 := by
  have he : det (embed R x) (embed S (act (sense t u) x)) = R*S*(sense t u).val.2 := by
    dsimp [det,embed,scale,act]
    linarith only [congrArg (fun r : ℝ => R*S*(sense t u).val.2*r) x.property]
  rw [he]
  apply mul_ne_zero (mul_pos hR hS).ne'
  cases u
  · exact neg_ne_zero.mpr ht
  · exact ht

theorem fix_child {p q u v : Plane} (h : det p q ≠ 0) (hu : u=O)
    (hr : tangent q v) (he : flex p q u v) : v=O := by
  subst u
  dsimp [flex,O] at he
  unfold tangent at hr
  have hp : p.1*v.1 + p.2*v.2 = 0 := by linarith only [he,hr]
  apply Prod.ext
  · change v.1=0
    apply (mul_eq_zero.mp (show det p q*v.1=0 from ?_)).resolve_left h
    unfold det
    linarith only [congrArg (fun a : ℝ => q.2*a) hp,congrArg (fun a : ℝ => p.2*a) hr]
  · change v.2=0
    apply (mul_eq_zero.mp (show det p q*v.2=0 from ?_)).resolve_left h
    unfold det
    linarith only [congrArg (fun a : ℝ => q.1*a) hp,congrArg (fun a : ℝ => p.1*a) hr]

theorem right_det {R S L : ℝ} (hR : 0 < R) (hS : 0 < S)
    (hL : 0 ≤ L) (hp : L^2=R^2+S^2) {p q : Plane}
    (hr : d O p = R) (hray : Ray S L p q) : det p q ≠ 0 := by
  obtain ⟨x,rfl⟩ := (radial_iff hR p).mp hr
  obtain ⟨u,rfl⟩ := (right_radial_iff hR hS hL hp x q).mp hray
  exact det_rot hR hS x J (by norm_num [J]) u

theorem chain_det {R : ℝ} (hR : 0 < R) {o : State} {t : ℕ → State} {m : ℕ} {p : ℕ → Plane}
    (hp : Chain R o t m p) (ht : ∀ i < m, (t i).val.2 ≠ 0) {i : ℕ} (hi : i < m) :
    det (p i) (p (i+1)) ≠ 0 := by
  obtain ⟨x,hx⟩ := (radial_iff hR _).mp (hp.2.1 i hi.le)
  obtain ⟨u,hu⟩ := (move_iff hR x (t i) (p (i+1))).mp
    ⟨hp.2.1 _ hi, by rw [← hx]; exact hp.2.2 i hi⟩
  rw [hx,hu]
  exact det_rot hR hR x (t i) (ht i hi) u

/-- All radial and tree equations. The centre and V₀ are pinned. -/
def Motion (m : ℕ) (p : ℕ → Plane) (A B C D : Plane) (v : ℕ → Plane)
    (vA vB vC vD : Plane) : Prop :=
  v 0 = O ∧ (∀ i ≤ m, tangent (p i) (v i)) ∧
  tangent A vA ∧ tangent B vB ∧ tangent C vC ∧ tangent D vD ∧
  (∀ i < m, flex (p i) (p (i+1)) (v i) (v (i+1))) ∧
  flex (p 0) A (v 0) vA ∧ flex (p 0) B (v 0) vB ∧ flex A C vA vC ∧ flex (p m) D (v m) vD

theorem framework_rigid {Q : ℝ} (hQ : 0 < Q) {t : ℕ → State} {m : ℕ}
    (ht : ∀ i < m, (t i).val.2 ≠ 0) {p : ℕ → Plane} {A B C D : Plane}
    (hf : Framework Q t m p A B C D) {v : ℕ → Plane} {vA vB vC vD : Plane}
    (hm : Motion m p A B C D v vA vB vC vD) :
    (∀ i ≤ m, v i = O) ∧ vA=O ∧ vB=O ∧ vC=O ∧ vD=O := by
  obtain ⟨hp,ha,hb,hc,hd⟩ := hf
  obtain ⟨h0,hr,ra,rb,rc,rd,he,ea,eb,ec,ed⟩ := hm
  have hR := mul_pos hQ Rpos
  have hA := mul_pos hQ apos
  have hB := mul_pos hQ bpos
  have hv : ∀ i ≤ m, v i = O := by
    intro i hi
    induction i with
    | zero => exact h0
    | succ i ih =>
      exact fix_child (chain_det hR hp ht hi) (ih (Nat.le_of_succ_le hi)) (hr _ hi) (he _ hi)
  have hVa := right_det hR hA (L := Q*(373*a/c)) (mul_nonneg hQ.le (by norm_num [a,c]))
    (by unfold R₀ a H c; ring) (hp.2.1 0 (Nat.zero_le _)) ha
  have hVb := right_det hR hB (L := Q*(348*H/c)) (mul_nonneg hQ.le (by norm_num [H,c]))
    (by unfold R₀ b a H c; ring) (hp.2.1 0 (Nat.zero_le _)) hb
  have hAc := right_det hA (mul_pos hQ cpos) (L := Q*365) (mul_nonneg hQ.le (by norm_num))
    (by unfold a c; ring) ha.1 hc
  have hVd := right_det hR hB (L := Q*(348*H/c)) (mul_nonneg hQ.le (by norm_num [H,c]))
    (by unfold R₀ b a H c; ring) (hp.2.1 m le_rfl) hd
  have v0 := fix_child hVa h0 ra ea
  exact ⟨hv,v0,fix_child hVb h0 rb eb,fix_child hAc v0 rc ec,fix_child hVd (hv m le_rfl) rd ed⟩

theorem dot_res_left (k : ℕ) (r : ℝ) (x y v : Vec) :
    dot k (residual r x y) v = dot k x v - r * dot k v y := by
  induction k with
  | zero => simp [dot]
  | succ k ih =>
    simp only [dot,ih]
    dsimp [residual]
    ring

/-- All pole vertices are held fixed. Here r is the pole circumradius. -/
def PoleMotion (ω : State) (k : ℕ) (r : ℝ) (p v : Vertex) : Prop :=
  ∀ i ≤ k+1, p.1.1*v.1.1+p.1.2*v.1.2 +
     dot (k+1) (residual r p.2 (simplex ω (k+1) i)) v.2 = 0

def TreeMotion (k : ℕ) (p q u v : Vertex) : Prop :=
  (p.1.1-q.1.1)*(u.1.1-v.1.1) + (p.1.2-q.1.2)*(u.1.2-v.1.2) +
    dot (k+1) (residual 1 p.2 q.2) (residual 1 u.2 v.2) = 0

theorem pole_motion (ω : State) (hω : ω.val.2 ≠ 0) {k : ℕ} {r : ℝ} (hr : 0 < r)
    {p v : Vertex} (hp : flat k p) (h : PoleMotion ω k r p v) :
    tangent p.1 v.1 ∧ flat k v := by
  have ha := h 0 (Nat.zero_le _)
  rw [dot_res_left,dot_zero _ _ hp] at ha
  have hz : flat k v := by
    apply simplex_spans ω hω k v.2
    intro i hi
    have hh := h i hi
    rw [dot_res_left,dot_zero _ _ hp] at hh
    apply mul_left_cancel₀ hr.ne'
    linarith only [ha,hh]
  rw [dot_zero _ _ hz] at ha
  exact ⟨by unfold tangent; linarith only [ha],hz⟩

theorem tree_motion {k : ℕ} {p q u v : Vertex} (hp : flat k p) (hq : flat k q)
    (h : TreeMotion k p q u v) : flex p.1 q.1 u.1 v.1 := by
  have hz : ∀ i < k+1, residual 1 p.2 q.2 i = 0 := by
    intro i hi
    simp [residual,hp i hi,hq i hi]
  unfold TreeMotion at h
  rw [dot_zero _ _ hz,add_zero] at h
  exact h

def SpatialMotion (ω : State) (k : ℕ) (Q : ℝ) (m : ℕ) (p : ℕ → Vertex)
    (A B C D : Vertex) (v : ℕ → Vertex) (vA vB vC vD : Vertex) : Prop :=
  (v 0).1=O ∧
  (∀ i ≤ m, PoleMotion ω k (Q*H) (p i) (v i)) ∧
  PoleMotion ω k (Q*H) A vA ∧ PoleMotion ω k (Q*H) B vB ∧
  PoleMotion ω k (Q*H) C vC ∧ PoleMotion ω k (Q*H) D vD ∧
  (∀ i < m, TreeMotion k (p i) (p (i+1)) (v i) (v (i+1))) ∧
  TreeMotion k (p 0) A (v 0) vA ∧ TreeMotion k (p 0) B (v 0) vB ∧
  TreeMotion k A C vA vC ∧ TreeMotion k (p m) D (v m) vD

/-- Trivial kernel in the gauge fixing all poles and V₀, for every placement,
including collisions. This does not assume that nonadjacent labels are distinct. -/
theorem spatial_rigid (ω : State) (hω : ω.val.2 ≠ 0) (k : ℕ) {Q : ℝ} (hQ : 0 < Q)
    {t : ℕ → State} {m : ℕ} (ht : ∀ i < m, (t i).val.2 ≠ 0)
    {p : ℕ → Vertex} {A B C D : Vertex} (hs : Spatial ω k Q t m p A B C D)
    {v : ℕ → Vertex} {vA vB vC vD : Vertex} (hm : SpatialMotion ω k Q m p A B C D v vA vB vC vD) :
    AllFlat k m v vA vB vC vD ∧
      (∀ i ≤ m, (v i).1 = O) ∧ vA.1=O ∧ vB.1=O ∧ vC.1=O ∧ vD.1=O := by
  obtain ⟨⟨fp,fa,fb,fc,fd⟩,hf⟩ := (spatial_iff ω hω k hQ t m p A B C D).mp hs
  obtain ⟨h0,hp,ha,hb,hc,hd,he,ea,eb,ec,ed⟩ := hm
  have hr := mul_pos hQ Hpos
  have rp := fun i hi => pole_motion ω hω hr (fp i hi) (hp i hi)
  obtain ⟨ra,va⟩ := pole_motion ω hω hr fa ha
  obtain ⟨rb,vb⟩ := pole_motion ω hω hr fb hb
  obtain ⟨rc,vc⟩ := pole_motion ω hω hr fc hc
  obtain ⟨rd,vd⟩ := pole_motion ω hω hr fd hd
  refine ⟨⟨fun i hi => (rp i hi).2,va,vb,vc,vd⟩,?_⟩
  apply framework_rigid hQ ht hf (v := fun i => (v i).1)
  exact ⟨h0,fun i hi => (rp i hi).1,ra,rb,rc,rd,
    fun i hi => tree_motion (fp i hi.le) (fp _ hi) (he i hi),
    tree_motion (fp 0 (Nat.zero_le _)) fa ea,tree_motion (fp 0 (Nat.zero_le _)) fb eb,
    tree_motion fa fc ec,tree_motion (fp m le_rfl) fd ed⟩

#print axioms det_rot
#print axioms framework_rigid
#print axioms spatial_rigid
end
end SignedWalk.Circle.Bars
