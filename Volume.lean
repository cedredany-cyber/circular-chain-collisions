import VolumeLaws
import Physical
namespace SignedWalk.Circle.Radix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

open Hull
namespace Physical
variable {k m : ℕ} {Q : ℝ}

def euclidean (Q : ℝ) (P : Pose k m) :=
  MeasureTheory.volume.real (convexHull ℝ (vertices Q P))

theorem content_body (Q : ℝ) (P : Pose k m) (hf : Flat P) :
    euclidean Q P = Measure.content k (Edge.body Q k m P.plan P.A.1 P.B.1 P.C.1 P.D.1) := by
  rw [euclidean,vertices_eq Q P hf,Measure.content,Edge.body,spatial_full]
  rfl

theorem compare (I : Input) (pos : 0 < Q) (odd : ∃ j, I.m=2*j+1) (P : Pose k I.m)
    (fr : Frame Q I.rotations P) :
    let T := Q^(k+2)*(mult k * T2 I.γ)
    (T < euclidean Q P ↔ T2 I.γ < (project Q P).area) ∧
    (T < euclidean Q P → euclidean Q P = Q^(k+2)*(mult k * (project Q P).area)) := by
  let W := Edge.body Q k I.m P.plan P.A.1 P.B.1 P.C.1 P.D.1
  let M := actual pole k
  let μ := Measure.content k
  obtain ⟨flat,bars⟩ := (frame_plan pos I.rotations P).mp fr
  obtain ⟨x,u,v,w,z,hc⟩ := (Bars.framework_iff pos _ _ _ _ _ _ _).mp bars
  obtain ⟨L,R,s,y,K,l,r,t,_,sg,cover,exactHull,select⟩ :=
    I.joined_at pos k P.plan P.A.1 P.B.1 P.C.1 P.D.1 x u v w z odd hc
  let Bk := Measure.scale Q (blocks (poleSet k M) L R s y K)
  have laws := Measure.laws pos k
  have eq := Measure.evaluate laws (center pole (by rw [pole_x];norm_num) k)
    (by linarith : 0 < L) (by linarith : 0 < R) (by linarith : 0 < K) sg y
  have upper : euclidean Q P ≤ μ Bk :=
    (content_body Q P flat).le.trans (laws.mono W _ (Measure.pieces _ _ _ _ _ _) cover)
  have same (a : Input.ok P.A.1 P.B.1 P.C.1 P.D.1) : euclidean Q P = μ Bk := by
    refine (content_body Q P flat).trans ?_
    exact congrArg μ (funext fun i => funext fun j => propext ⟨cover i j,(exactHull a).1 i j⟩)
  have hn : Bars.coded 1 I.rotations I.m (project Q P).p (project Q P).A (project Q P).B
      (project Q P).C (project Q P).D x u v w z := by
    rw [project_p]
    exact (IntegerBars.normalize_code pos _ _ _ _ _ _ _ _ _ _ _ _).mp hc
  have ho : Input.ok P.A.1 P.B.1 P.C.1 P.D.1 ↔ Input.ok (project Q P).A (project Q P).B
      (project Q P).C (project Q P).D := by
    have e (a : Plane) : contract Q (IntegerBars.normalize Q a) = a := IntegerBars.unscale pos a
    have g := Input.enlarge_ok pos (IntegerBars.normalize Q P.A.1) (IntegerBars.normalize Q P.B.1)
      (IntegerBars.normalize Q P.C.1) (IntegerBars.normalize Q P.D.1)
    rw [e,e,e,e] at g
    exact g
  have high := I.coded_area _ _ _ _ _ x u v w z odd hn
  constructor
  · constructor
    · intro big
      obtain ⟨ok,g⟩ := select.mp (lt_of_lt_of_le big (upper.trans eq.le))
      exact high.mpr ⟨ho.mp ok,g⟩
    · intro large
      obtain ⟨ok,g⟩ := high.mp large
      exact (select.mpr ⟨ho.mpr ok,g⟩).trans_eq ((same (ho.mpr ok)).trans eq).symm
  · intro big
    obtain ⟨ok,_⟩ := select.mp (lt_of_lt_of_le big (upper.trans eq.le))
    have value : (project Q P).area = I.score x := I.exact_score _ _ _ _ _ _ _ _ _ _ odd hn (ho.mp ok)
    rw [value]
    exact ((same ok).trans eq).trans (exactHull ok).2

#print axioms content_body
#print axioms compare
end Physical

end
end SignedWalk.Circle.Radix
