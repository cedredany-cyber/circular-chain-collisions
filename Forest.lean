import Count
import IntegerBarsHull
namespace SignedWalk.Circle.Radix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Edge
open Codes.Graph IntegerBars
variable {U : Type} [Fintype U] {n m : ℕ} (G : Inc U n) {o : ℕ → Col U n} (perm : Codes.Ordered m o)
variable {q : ℝ} (h : (enc G perm).Admissible q)

def collision (P : Pose m) := ∃ l u, l < u ∧ u ≤ m ∧ P.p l = P.p u

theorem physical {P : Pose m} {e : E n} {t : Tag} (lab : label G perm h P e t) :
    collision P ↔ Hit G o m e t.1 := by
  obtain ⟨b,r,u,w⟩ := t
  obtain ⟨x,v,z,hc,hg,hf⟩ := lab
  have fit : (setup G perm).agrees x (word G e b) ∨ (setup G perm).agrees x
      (fun a => -word G e b a) := by
    cases r
    · exact Or.inl hf
    · exact Or.inr hf
  refine Iff.trans ?_ (actual_hit perm h e b x fit)
  have both (i j : ℕ) (l : i < j) (r : j ≤ m) :
      P.p i = P.p j ↔ walk ((enc G perm).book q h).model x i =
        walk ((enc G perm).book q h).model x j := by
    rw [hc.1 _ (l.le.trans r),hc.1 _ r]
    constructor
    · intro a
      exact mul_left_cancel (Bars.embed_inj (mul_pos one_pos Bars.Rpos) a :
        J * walk ((enc G perm).book q h).model x i = J * walk ((enc G perm).book q h).model x j)
    · intro a
      exact congrArg (fun y => Bars.embed (1*Bars.R₀) (act J y)) a
  exact ⟨fun ⟨i,j,l,r,e⟩ => ⟨i,j,l,r,(both i j l r).mp e⟩,
    fun ⟨i,j,l,r,e⟩ => ⟨i,j,l,r,(both i j l r).mpr e⟩⟩

theorem no_other {P : Pose m} (hp : win G perm h P) (i : ℕ) (hi : i ≤ m) :
    [P.p i,Bars.O,P.A,P.B,P.C,P.D].Nodup := by
  obtain ⟨_,_,_,_,_,_,ho,_⟩ := (picked G perm h P).mp hp
  have k : P.C.2*P.D.2 < 0 := ho.2
  exact Bars.no_auxiliary_collisions one_pos hp.1 (by intro a;rw [a,mul_zero] at k;exact lt_irrefl _ k) i hi

def edges (S : E n → Prop) : Prop :=
  ∀ e (P : Pose m), win G perm h P → P.area = score G perm q e → (collision P ↔ S e)
theorem realized (S : E n → Prop) :
    edges G perm h S ↔ ∀ e b, Hit G o m e b ↔ S e := by
  constructor
  · intro hm e b
    obtain ⟨P,l⟩ := realize G perm h e (b,false,false,false)
    exact (physical G perm h l).symm.trans (hm e P ((picked G perm h P).mpr ⟨_,_,l⟩) (level G perm h l))
  · intro a e P hp hv
    obtain ⟨i,t,l⟩ := (picked G perm h P).mp hp
    have := (scores G perm h i e).mp ((level G perm h l).symm.trans hv)
    subst i
    exact (physical G perm h l).trans (a e t.1)

theorem classification (g : Simple G) (k : ℕ) :
    let M := Fintype.card (Col U n)
    ∃ (q : ℚ) (Q : ℕ) (T : ℤ)
        (ha : ∀ (o : ℕ → Col U n) (ho : Codes.Ordered M o), (enc G ho).Admissible q),
      0 < Q ∧ 0 < T ∧
      (∀ (o : ℕ → Col U n) (ho : Codes.Ordered M o),
        let I := (enc G ho).book q (ha o ho)
        Rescaled I k Q ∧ (Q:ℝ)^(k+2)*threshold I k = T) ∧
      ∀ S : E n → Prop, LinearForest G S ↔
      ∃ (o : ℕ → Col U n) (ho : Codes.Ordered M o), edges G ho (ha o ho) S := by
  classical
  have empty : LinearForest G (fun _ => False) := by
    refine ⟨fun u => (Fintype.equivFin U u).val,?_,fun _ h => False.elim h⟩
    exact fun _ _ he => (Fintype.equivFin U).injective (Fin.ext he)
  obtain ⟨p,hp,_⟩ := (patterns g _).mp empty
  obtain ⟨q,hq,Q,T,hQ,hT,all⟩ := common_scale (enc G hp) k
  let ha (o : ℕ → Col U n) (ho : Codes.Ordered (Fintype.card (Col U n)) o) :
      (enc G ho).Admissible q := reorder_admissible (enc G hp) o ho hq
  refine ⟨q,Q,T,ha,hQ,hT,all,fun S => ?_⟩
  rw [patterns g S]
  exact ⟨fun ⟨o,h,l⟩ => ⟨o,h,(realized G h (ha o h) S).mpr l⟩,
    fun ⟨o,h,l⟩ => ⟨o,h,(realized G h (ha o h) S).mp l⟩⟩

#print axioms physical
#print axioms no_other
#print axioms classification
end Edge

end
end SignedWalk.Circle.Radix
