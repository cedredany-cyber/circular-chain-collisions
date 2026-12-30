import PhysicalDirect
import AdverseNoise

/-!
Physical injectivity for every representative of a selected direct
congruence class. The list of genuine labels contains each pole once
and V₀ once. The repeated reference to V₀ is not an additional vertex.
-/
namespace SignedWalk.Circle.Radix.Physical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
variable {k m : ℕ}

def locations (R : Raw k m) : Ix m ⊕ Fin (k+1) → Vertex k :=
  Sum.elim R.point (fun i ↦ R.refs (some i))

def Collision (R : Raw k m) : Prop := ¬ Function.Injective (locations R)

theorem collision_congr {R S : Raw k m} (hr : Direct.Related R S) :
    Collision R ↔ Collision S := by
  obtain ⟨f,hf,ha,hp⟩ := hr
  have he : locations S = f ∘ locations R := by
    funext j
    rcases j with j|j
    · exact (hp j).symm
    · exact (ha _).symm
  have hinj : Function.Injective f := by
    intro x y heq
    apply Direct.sd_eq_zero
    rw [←hf.metric,heq,Direct.sd_zero]
  unfold Collision
  rw [he]
  exact not_congr ⟨fun h ↦ hinj.comp h,fun h ↦ h.of_comp⟩

lemma anchor_injective {Q : ℝ} (hQ : 0 < Q) (k : ℕ) :
    Function.Injective (fun i : Fin (k+1) ↦ Direct.anchor Q pole (some i)) := by
  cases k with
  | zero => intro i j _; omega
  | succ k =>
    intro i j eq
    apply Fin.ext
    apply AdverseNoise.simplex_inj k i.val j.val (by omega) (by omega)
    intro l hl
    have hc := congrFun (congrArg Prod.snd eq) ⟨l,hl⟩
    exact mul_left_cancel₀ (mul_pos hQ Bars.Hpos).ne' hc

lemma all_injective {Q : ℝ} (hQ : 0 < Q) (P : Pose k m)
    (aux : ∀ i, [(P.seq i).1,Bars.O,P.A.1,P.B.1,P.C.1,P.D.1].Nodup) :
    Function.Injective (locations (pinned Q P)) ↔ Function.Injective P.seq := by
  let V : Fin 4 → Vertex k := ![P.A,P.B,P.C,P.D]
  let L : List Plane := [P.A.1,P.B.1,P.C.1,P.D.1]
  have atV (i : Fin 4) : (V i).1 = L.get i := by fin_cases i <;> rfl
  have hL : (Bars.O :: L).Nodup := (List.nodup_cons.mp (aux 0)).2
  have dis (i : Fin (m+1)) : (P.seq i).1 ∉ Bars.O :: L :=
    (List.nodup_cons.mp (aux i)).1
  have inj : Function.Injective V := by
    intro i j he
    have hh := congrArg Prod.fst he
    rw [atV,atV] at hh
    exact (List.nodup_iff_injective_get.mp (List.nodup_cons.mp hL).2) hh
  have side (i : Fin (m+1)) (j : Fin 4) : P.seq i ≠ V j := by
    intro he
    apply dis i
    rw [he,atV]
    exact .tail _ (List.get_mem _ _)
  have noPole (u : Ix m) (i : Fin (k+1)) : read P u ≠ Direct.anchor Q pole (some i) := by
    intro e
    have ey : (read P u).1 = Bars.O := congrArg Prod.fst e
    rcases u with j|j
    · apply dis j
      rw [show (P.seq j).1 = Bars.O from ey]
      exact .head _
    · have h : (V j).1 = Bars.O := ey
      rw [atV] at h
      exact (List.nodup_cons.mp hL).1 (h ▸ List.get_mem L j)
  change Function.Injective (Sum.elim (Sum.elim P.seq V)
    (fun i : Fin (k+1) ↦ Direct.anchor Q pole (some i))) ↔ _
  rw [Sum.elim_injective,Sum.elim_injective]
  exact ⟨fun h ↦ h.1.1,fun h ↦ ⟨⟨h,inj,side⟩,anchor_injective hQ k,noPole⟩⟩

open Codes.Graph
variable {U : Type} [Fintype U] {n : ℕ} (G : Inc U n) {o : ℕ → Col U n} (perm : Codes.Ordered m o)
variable {q : ℝ} (h : (Edge.enc G perm).Admissible q)

theorem selected_code {Q : ℝ} (hQ : 0 < Q) (e : E n) (P : Pose k m)
    (hs : Selected G perm h Q e P) :
    (P.D.1).2 ≠ 0 ∧
    ∀ i j : Fin (m+1), i < j →
      (P.seq i = P.seq j ↔ Codes.restrict o i.val j.val = D G e) := by
  obtain ⟨hf,hw,hv⟩ := (selected_iff G perm h hQ e P).mp hs
  obtain ⟨f,t,l⟩ := (Edge.picked G perm h (project Q P)).mp hw
  have hex := (Edge.scores G perm h f e).mp ((Edge.level G perm h l).symm.trans hv)
  subst f
  obtain ⟨x,v,z,hc,hg,hx⟩ := l
  have fit : Edge.matchesFibre G perm x e t.1 := by
    unfold Edge.signed at hx
    split at hx
    · exact .inr hx
    · exact .inl hx
  constructor
  · intro hn
    have hu : (project Q P).C.2 * (project Q P).D.2 < 0 := hg.2
    simp [project,IntegerBars.normalize,hn] at hu
  · intro i j hij
    have a := Edge.realized_return G perm h one_pos _ _ _ _ _ x _ v _ z hc e t.1 fit
      (show i.val < j.val from hij) (show j.val ≤ m by omega)
    rw [project_p] at a
    simp only [IntegerBars.projection,Pose.plan,Pose.p,expand,atN_fin,
      IntegerBars.normalize_inj hQ] at a
    rw [←a]
    exact ⟨congrArg Prod.fst, fun t ↦ Prod.ext t ((hf.1 i).trans (hf.1 j).symm)⟩

theorem selected_collision {Q : ℝ} (hQ : 0 < Q) (e : E n) (P : Pose k m)
    (hs : Selected G perm h Q e P) (b : Bool) :
    Collision (pinned Q P) ↔ Hit G o m e b := by
  obtain ⟨hD,hr⟩ := selected_code G perm h hQ e P hs
  have hb := ((frame_plan hQ _ _).mp hs.1).2
  have aux (i : Fin (m+1)) : [(P.seq i).1,Bars.O,P.A.1,P.B.1,P.C.1,P.D.1].Nodup := by
    simpa only [Pose.plan,Pose.p,expand,atN_fin] using
      Bars.no_auxiliary_collisions hQ hb hD i.val (by omega)
  rw [Collision,all_injective hQ P aux]
  constructor
  · intro hni
    obtain ⟨i,j,he,hn⟩ := Function.not_injective_iff.mp hni
    have step (i j : Fin (m+1)) (hij : i < j) (eq : P.seq i = P.seq j) : Hit G o m e b :=
      ⟨i.val,j.val,hij,by omega,
        (block_exact (I:=G) perm e b _ _ hij (by omega)).mpr ((hr i j hij).mp eq)⟩
    rcases lt_or_gt_of_ne hn with lt|gt
    · exact step i j lt he
    · exact step j i gt he.symm
  · rintro ⟨i,j,hij,hj,hb⟩ hin
    have he := hin ((hr ⟨i,by omega⟩ ⟨j,by omega⟩ hij).mpr
      ((block_exact (I:=G) perm e b i j hij hj).mp hb))
    exact hij.ne (congrArg Fin.val he)

#print axioms collision_congr
#print axioms all_injective
#print axioms selected_code
#print axioms selected_collision

end
end SignedWalk.Circle.Radix.Physical

