/-
Infinitesimal velocities on the actual labelled chain, auxiliary bars and
all pole-pole and pole-vertex bars. No pole velocity is pinned in Motion.
-/
import FlexBase
import PhysicalDirect

namespace SignedWalk.Circle.Direct.Flex
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
open Radix
open Radix.Physical hiding Raw
variable {k m : ℕ} {Q : ℝ} {w : State}

def tree (m : ℕ) (u v : Ix m) : Prop :=
  (∃ i : ℕ, ∃ hi : i<m, u=idx m i hi.le ∧ v=idx m (i+1) hi) ∨
  (u=idx m 0 (Nat.zero_le m) ∧ v=.inr 0) ∨
  (u=idx m 0 (Nat.zero_le m) ∧ v=.inr 1) ∨
  (u=.inr 0 ∧ v=.inr 2) ∨
  (u=idx m m le_rfl ∧ v=.inr 3)

/-- V₀ and the entry none label a single vertex. -/
structure Motion (P V : Physical.Raw k m) : Prop where
  root : V.point (idx m 0 (Nat.zero_le m)) = V.refs none
  base : ∀ i j, first (P.refs i) (P.refs j) (V.refs i) (V.refs j)
  spoke : ∀ u j, first (P.point u) (P.refs (some j)) (V.point u) (V.refs (some j))
  edge : ∀ u v, tree m u v → first (P.point u) (P.point v) (V.point u) (V.point v)

def adjust (P V : Physical.Raw k m) (F : Space k → Space k) : Physical.Raw k m :=
  ⟨fun i => V.refs i - F (P.refs i),fun i => V.point i - F (P.point i)⟩

theorem Motion.subtract {P V : Physical.Raw k m}
    (root : P.point (idx m 0 (Nat.zero_le m)) = P.refs none)
    (h : Motion P V) {F : Space k → Space k} (hF : Euclidean F) :
    Motion P (adjust P V F) := by
  refine ⟨?_,fun i j => (h.base i j).sub (hF _ _),
    fun u j => (h.spoke u j).sub (hF _ _),fun u v he => (h.edge u v he).sub (hF _ _)⟩
  simp only [adjust,h.root,root]

theorem tangent (hQ : 0 < Q) (hw : w.val.2 ≠ 0) {p v : Space k}
    (h : ∀ i : Fin (k+1), first p (anchor Q w (some i)) v 0) :
    v.2 = 0 ∧ Bars.tangent p.1 v.1 := by
  have hh (i : Fin (k+1)) :
      Q*Bars.H * Bars.dot k (extend v.2) (Bars.simplex w k i.val) = ip p v := by
    have hu := h i
    rw [first,sub_zero,subL,comm (anchor Q w (some i)) v,pole_ip] at hu
    exact (sub_eq_zero.mp hu).symm
  have hz : v.2 = 0 := by
    apply span_aux w hw
    intro i
    exact mul_left_cancel₀ (mul_pos hQ Bars.Hpos).ne' ((hh i).trans (hh 0).symm)
  refine ⟨hz,?_⟩
  have he := hh 0
  rw [ip,hz,dot_zero_right,Bars.dot_zero _ _ (fun j _ => extend_zero j),mul_zero,add_zero] at he
  exact he.symm

lemma plan_edge {p q u v : Space k} (hu : u.2=0) (hv : v.2=0) (h : first p q u v) :
    Bars.flex p.1 q.1 u.1 v.1 := by
  simp only [first,ip,Prod.fst_sub,Prod.snd_sub,hu,hv,sub_zero,dot_zero_right,add_zero] at h
  exact h

theorem child {p q u v : Space k} (h : first p q u v) (hn : Bars.det p.1 q.1 ≠ 0)
    (hu : u=0) (hv : v.2=0 ∧ Bars.tangent q.1 v.1) : v=0 := by
  have e := plan_edge (show u.2=0 by rw [hu];rfl) hv.1 h
  exact Prod.ext (Bars.fix_child hn (by rw [hu];rfl) hv.2 e) hv.1

def chain (p : Ix m → Space k) (i : ℕ) :=
  if hi : i ≤ m then (p (idx m i hi)).1 else Bars.O

theorem fixed_bar {p : Ix m → Space k} {t : ℕ → State} (hQ : 0 < Q)
    (hp : Along (fixed Q pole p) Q t) :
    Bars.Framework Q t m (chain p) (p (.inr 0)).1 (p (.inr 1)).1
      (p (.inr 2)).1 (p (.inr 3)).1 := by
  have hh : Physical.Frame Q t (Physical.decode p) := by
    apply (along_iff hQ t (Physical.decode p)).mp
    rw [pinned,read_decode]
    exact hp
  have hc : (Physical.decode p).plan = chain p := by
    funext i
    unfold Pose.plan Pose.p Pose.atN expand chain
    split <;> rfl
  have h : Bars.Framework Q t m (Physical.decode p).plan (Physical.decode p).A.1 (Physical.decode p).B.1
      (Physical.decode p).C.1 (Physical.decode p).D.1 := by
    cases k with
    | zero => exact hh
    | succ k => exact ((Bars.spatial_iff pole pole_pos.ne' k hQ _ _ _ _ _ _ _).mp hh).2
  rw [hc] at h
  exact h

theorem pinned_zero {p : Ix m → Space k} {t : ℕ → State} (hQ : 0 < Q)
    (ht : ∀ i < m, (t i).val.2 ≠ 0)
    (hp : Along (fixed Q pole p) Q t) {V : Physical.Raw k m}
    (hm : Motion (fixed Q pole p) V) (hz : ∀ i, V.refs i=0) :
    ∀ u, V.point u=0 := by
  have htang (u : Ix m) : (V.point u).2=0 ∧ Bars.tangent (p u).1 (V.point u).1 := by
    apply tangent hQ pole_pos.ne'
    intro i
    simpa only [fixed,hz] using hm.spoke u i
  have he (u v : Ix m) (h : tree m u v) :=
    plan_edge (htang u).1 (htang v).1 (hm.edge u v h)
  have hc : Bars.Motion m (chain p)
      (p (.inr 0)).1 (p (.inr 1)).1 (p (.inr 2)).1 (p (.inr 3)).1
      (chain V.point) (V.point (.inr 0)).1 (V.point (.inr 1)).1
      (V.point (.inr 2)).1 (V.point (.inr 3)).1 := by
    refine ⟨?_,?_,(htang _).2,(htang _).2,(htang _).2,(htang _).2,?_,?_,?_,?_,?_⟩
    · simp [chain,hm.root,hz,Bars.O];rfl
    · intro i hi
      simp only [chain,dite_eq_left hi]
      exact (htang _).2
    · intro i hi
      simp only [chain,dite_eq_left hi.le,dite_eq_left (show i+1 ≤ m from hi)]
      exact he _ _ (.inl ⟨i,hi,rfl,rfl⟩)
    · simp only [chain,dite_eq_left (Nat.zero_le _)]
      exact he _ _ (.inr (.inl ⟨rfl,rfl⟩))
    · simp only [chain,dite_eq_left (Nat.zero_le _)]
      exact he _ _ (.inr (.inr (.inl ⟨rfl,rfl⟩)))
    · exact he _ _ (.inr (.inr (.inr (.inl ⟨rfl,rfl⟩))))
    · simp only [chain,dite_eq_left (le_refl m)]
      exact he _ _ (.inr (.inr (.inr (.inr ⟨rfl,rfl⟩))))
  obtain ⟨hover,ha,hb,hc,hd⟩ := Bars.framework_rigid hQ ht (fixed_bar hQ hp) hc
  intro u
  refine Prod.ext ?_ (htang u).1
  rcases u with i|i
  · have hh := hover i.val (by omega)
    rw [chain,dite_eq_left (show i.val ≤ m by omega)] at hh
    exact hh
  · fin_cases i
    · exact ha
    · exact hb
    · exact hc
    · exact hd

theorem fixed_euclidean {p : Ix m → Space k} {t : ℕ → State} (hQ : 0 < Q)
    (ht : ∀ i < m, (t i).val.2 ≠ 0)
    (hp : Along (fixed Q pole p) Q t) {V : Physical.Raw k m}
    (hm : Motion (fixed Q pole p) V) :
    ∃ F, Euclidean F ∧ (∀ i, F (anchor Q pole i) = V.refs i) ∧ ∀ u, F (p u)=V.point u := by
  obtain ⟨F,hF,h⟩ := anchor_field hQ pole pole_pos.ne' V.refs hm.base
  have hh := hm.subtract hp.1 hF
  have hz : ∀ i, (adjust (fixed Q pole p) V F).refs i = 0 := by
    intro i
    simp [adjust,fixed,h]
  have hu := pinned_zero hQ ht hp hh hz
  exact ⟨F,hF,h,fun u => (sub_eq_zero.mp (hu u)).symm⟩

#print axioms fixed_bar
#print axioms pinned_zero
#print axioms fixed_euclidean
end
end SignedWalk.Circle.Direct.Flex
