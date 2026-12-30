import EdgeLevels
namespace SignedWalk.Circle.Radix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Edge
open Codes.Graph
abbrev Tag := Bool × Bool × Bool × Bool
theorem sixteen : Fintype.card Tag = 16 := by simp [Tag,Fintype.card_prod]
structure Pose (m : ℕ) where
  seq : Fin (m+1) → Plane
  A : Plane
  B : Plane
  C : Plane
  D : Plane
variable {U : Type} [Fintype U] {n m : ℕ} (G : Inc U n) {o : ℕ → Col U n} (perm : Codes.Ordered m o)
variable {q : ℝ} (h : (enc G perm).Admissible q)
def Pose.p (P : Pose m) (i : ℕ) := if hi : i ≤ m then P.seq ⟨i,by omega⟩ else Bars.O
def Pose.area (P : Pose m) := Input.area P.p m P.A P.B P.C P.D
def win (P : Pose m) :=
  let I := (enc G perm).book q h
  Bars.Framework 1 I.rotations m P.p P.A P.B P.C P.D ∧ Hull.T2 I.γ < P.area
def label (P : Pose m) (e : E n) (t : Tag) :=
  let I := (enc G perm).book q h
  ∃ x v z, Bars.coded 1 I.rotations m P.p P.A P.B P.C P.D x t.2.2.1 v t.2.2.2 z ∧
    Input.ok P.A P.B P.C P.D ∧ (enc G perm).agrees x (signed G e t.1 t.2.1)

theorem realize (e : E n) (t : Tag) : ∃ P, label G perm h P e t := by
  let I := (enc G perm).book q h
  let x := stream o (signed G e t.1 t.2.1)
  let v := !t.2.2.1
  let z := Bars.wanted (act J (walk I.model x m)) t.2.2.2
  let P : Pose m :=
    ⟨fun i => Bars.embed (1*Bars.R₀) (act J (walk I.model x i.val)),
      Bars.embed (1*Bars.a) (Bars.horizontal t.2.2.1),
      Bars.embed (1*Bars.b) (Bars.horizontal v),
      Bars.embed (1*Bars.c) (Bars.vertical t.2.2.2),
      Bars.embed (1*Bars.b) (Bars.quarter (act J (walk I.model x m)) z)⟩
  have hc : Bars.coded 1 I.rotations m P.p P.A P.B P.C P.D x t.2.2.1 v t.2.2.2 z :=
    ⟨fun i hi => by rw [Pose.p,dite_eq_left hi];rfl,rfl,rfl,rfl,rfl⟩
  exact ⟨P,x,v,z,hc,(Bars.favourable_iff one_pos hc (I.end_ne x (enc G perm).odd)).mpr
    ⟨rfl,rfl⟩,fun i _ => stream_ok o (signsOk G e _ _) i⟩

theorem level {P : Pose m} {e : E n} {t : Tag} (hp : label G perm h P e t) :
    P.area = score G perm q e := by
  obtain ⟨x,v,z,hc,ho,hf⟩ := hp
  have ha := ((enc G perm).book q h).value _ _ _ _ _ x _ v _ z (enc G perm).odd hc ho
  rw [keyed G perm h x e t.1 t.2.1 hf] at ha
  exact ha

theorem picked (P : Pose m) : win G perm h P ↔ ∃ e t, label G perm h P e t := by
  refine ((enc G perm).encoded_winner h P.p P.A P.B P.C P.D (enc G perm).odd).trans ?_
  constructor
  · rintro ⟨x,u,v,w,z,a,hc,ho,hm,hf⟩
    obtain ⟨e,b,rfl⟩ := (models_iff G a).mp hm
    rcases hf with l|r
    · exact ⟨e,(b,false,u,w),x,v,z,hc,ho,l⟩
    · exact ⟨e,(b,true,u,w),x,v,z,hc,ho,r⟩
  · rintro ⟨e,⟨b,r,u,w⟩,x,v,z,hc,ho,hf⟩
    refine ⟨x,u,v,w,z,assign G e b,hc,ho,assign_ok G e b,?_⟩
    cases r
    · exact Or.inl hf
    · exact Or.inr hf

theorem single {P : Pose m} {e f : E n} {t s : Tag}
    (l : label G perm h P e t) (r : label G perm h P f s) : e = f ∧ t = s := by
  obtain ⟨b,i,u,w⟩ := t
  obtain ⟨c,j,u',w'⟩ := s
  obtain ⟨x,v,z,hc,_,hx⟩ := l
  obtain ⟨y,v',z',hd,_,hy⟩ := r
  let I := (enc G perm).book q h
  obtain ⟨he,hu,_,hw,_⟩ := Bars.framework_unique one_pos
    (fun i hi => (nondegenerate I i hi).ne') hc hd
  have ha : signed G e b i = signed G f c j := by
    funext a
    obtain ⟨k,⟨hk,rfl⟩,_⟩ := perm a
    exact (hx k hk).symm.trans ((congrArg Codes.sign (he k hk)).trans (hy k hk))
  have hij : i = j := by
    have hn := congrFun ha none
    cases i <;> cases j <;> simp [signed,(checked G e b).1.2,(checked G f c).1.2] at hn ⊢
  subst j
  have hab : word G e b = word G f c := by
    cases i
    · exact ha
    · funext a
      exact neg_inj.mp (congrFun ha a)
  obtain ⟨rfl,rfl⟩ := (word_inj G e f b c).mp hab
  change u = u' at hu
  change w = w' at hw
  subst u';subst w'
  exact ⟨rfl,rfl⟩

theorem unique {P Q : Pose m} {e : E n} {t : Tag}
    (l : label G perm h P e t) (r : label G perm h Q e t) : P = Q := by
  obtain ⟨x,v,z,hc,hg,hx⟩ := l
  obtain ⟨y,v',z',hd,hh,hy⟩ := r
  let I := (enc G perm).book q h
  have move (i : ℕ) (hi : i ≤ m) : walk I.model x i = walk I.model y i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have s : x i = y i := Codes.sign_inj ((hx i hi).trans (hy i hi).symm)
      rw [walk,walk,s,ih (by omega)]
  obtain ⟨hv,hz⟩ := (Bars.favourable_iff one_pos hc (I.end_ne x (enc G perm).odd)).mp hg
  obtain ⟨hv',hz'⟩ := (Bars.favourable_iff one_pos hd (I.end_ne y (enc G perm).odd)).mp hh
  have ee : walk (spins J I.rotations) x m = walk (spins J I.rotations) y m := move m le_rfl
  rw [ee] at hz
  have vv := hv.trans hv'.symm
  have zz := hz.trans hz'.symm
  clear hv hv' hz hz'
  subst v';subst z'
  obtain ⟨hp,ha,hb,hc,hD⟩ := hc
  obtain ⟨hr,ha',hb',hc',hd'⟩ := hd
  rw [ee] at hD
  have hs : P.seq = Q.seq := by
    funext j
    have hu := hp j.val (by omega)
    rw [show walk (spins J I.rotations) x j.val = walk (spins J I.rotations) y j.val
          from move j.val (by omega),←hr j.val (by omega)] at hu
    simpa [Pose.p,show j.val ≤ m by omega] using hu
  have a := ha.trans ha'.symm
  have b := hb.trans hb'.symm
  have c := hc.trans hc'.symm
  have d := hD.trans hd'.symm
  cases P;cases Q
  simp only [Pose.mk.injEq];exact ⟨hs,a,b,c,d⟩

def Fibre (e : E n) := {P : Pose m // win G perm h P ∧ P.area = score G perm q e}
def exact_fibre (e : E n) : Tag ≃ Fibre G perm h e := by
  let f : Tag → Fibre G perm h e := fun t =>
    let P := (realize G perm h e t).choose
    let l := (realize G perm h e t).choose_spec
    ⟨P,(picked G perm h P).mpr ⟨e,t,l⟩,level G perm h l⟩
  have lab (t : Tag) : label G perm h (f t).val e t := (realize G perm h e t).choose_spec
  apply Equiv.ofBijective f
  constructor
  · intro s t eq
    have l := lab s
    rw [eq] at l
    exact (single G perm h l (lab t)).2
  · rintro ⟨P,hp,ha⟩
    obtain ⟨i,t,l⟩ := (picked G perm h P).mp hp
    have eq := (scores G perm h i e).mp ((level G perm h l).symm.trans ha)
    subst i
    exact ⟨t,Subtype.ext (unique G perm h (lab t) l)⟩

theorem cardinal (e : E n) : ∃ f : Fintype (Fibre G perm h e),
    @Fintype.card _ f = 16 := by
  let f := Fintype.ofEquiv _ (exact_fibre G perm h e)
  exact ⟨f,(Fintype.card_congr (exact_fibre G perm h e).symm).trans sixteen⟩
#print axioms picked
#print axioms exact_fibre
#print axioms cardinal
end Edge

end
end SignedWalk.Circle.Radix
