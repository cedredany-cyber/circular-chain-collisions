import Spatial
import HullScale
/-!
Geometric winner certificates linked to the signed code. HullScale
provides the geometric theorem, which Spatial's imports do not include.
Bars.Spatial with parameter n uses n+1 polar coordinates. The physical
factor is therefore mult (n+1) and the ambient dimension is n+3.
-/
namespace SignedWalk.Circle.Radix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
open Finset

theorem concrete_factor (k : ℕ) : Hull.factor k (Hull.actual pole k) = mult k := by
  unfold mult Hull.factor Hull.poleVolume
  rw [Hull.actual_det,Hull.scaled_det]

namespace Input
variable (I : Input)

def labels (p : ℕ → Plane) (m : ℕ) (A B C D : Plane) (q : Plane) :=
  q=A ∨ q=B ∨ q=C ∨ q=D ∨ points p m q

def score (x : Word) : ℝ :=
  (Hull.a+Hull.b)*(Hull.c+Hull.b*(I.err (range I.m) x).val.1)/2

def joinedClaim (Q : ℝ) (k : ℕ) (p : ℕ → Plane) (A B C D : Plane) (x : Word) :=
  let T := Hull.actual pole k
  let P := Hull.poleSet k T
  let W := Hull.full (Hull.poleSet k (Hull.dilate Q T)) (labels p I.m A B C D)
  ∃ L R s v K, 225 ≤ L ∧ 225 ≤ R ∧ 225 ≤ K ∧ |v| ≤ 1 ∧ (s=1 ∨ s= -1) ∧
    (∀ y t, W y t → Hull.scaledBlocks Q P L R s v K y t) ∧
    (ok A B C D →
       (∀ y t, Hull.scaledBlocks Q P L R s v K y t → W y t) ∧
       Hull.fanVol k (Hull.dilate Q T) (Hull.stretch Q (Hull.coneFan L R 0 Hull.c v K s)) =
         Q^(k+2) * (mult k * I.score x)) ∧
    (Q^(k+2) * (mult k * Hull.T2 I.γ) <
       Hull.fanVol k (Hull.dilate Q T) (Hull.stretch Q (Hull.coneFan L R 0 Hull.c v K s)) ↔
      ok A B C D ∧ I.good x)

def enlarge (Q : ℝ) (p : ℕ → Plane) : ℕ → Plane := fun i => Hull.contract Q (p i)

theorem enlarge_labels (Q : ℝ) (p : ℕ → Plane) (m : ℕ) (A B C D : Plane) :
    Hull.image Q (labels p m A B C D) =
      labels (enlarge Q p) m (Hull.contract Q A) (Hull.contract Q B)
        (Hull.contract Q C) (Hull.contract Q D) := by
  funext y
  apply propext
  constructor
  · rintro ⟨q,h,rfl⟩
    rcases h with rfl|rfl|rfl|rfl|⟨i,hi,rfl⟩
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr (.inl rfl))
    · exact .inr (.inr (.inr (.inl rfl)))
    · exact .inr (.inr (.inr (.inr ⟨i,hi,rfl⟩)))
  · rintro (rfl|rfl|rfl|rfl|⟨i,hi,rfl⟩)
    · exact ⟨A,.inl rfl,rfl⟩
    · exact ⟨B,.inr (.inl rfl),rfl⟩
    · exact ⟨C,.inr (.inr (.inl rfl)),rfl⟩
    · exact ⟨D,.inr (.inr (.inr (.inl rfl))),rfl⟩
    · exact ⟨p i,.inr (.inr (.inr (.inr ⟨i,hi,rfl⟩))),rfl⟩

theorem enlarge_ok {Q : ℝ} (pos : 0 < Q) (A B C D : Plane) :
    ok (Hull.contract Q A) (Hull.contract Q B) (Hull.contract Q C) (Hull.contract Q D) ↔
      ok A B C D := by
  have aux (a b : ℝ) : Q*a*(Q*b) < 0 ↔ a*b < 0 := by
    rw [show Q*a*(Q*b)=Q^2*(a*b) by ring]
    have comp : Q^2*(a*b) < Q^2*0 ↔ a*b < 0 := mul_lt_mul_iff_right₀ (pow_pos pos 2)
    simpa only [mul_zero] using comp
  dsimp only [ok,Hull.favourable,Hull.contract]
  rw [aux,aux]

theorem joined_dilation {Q : ℝ} (pos : 0 < Q) (k : ℕ)
    (p : ℕ → Plane) (A B C D : Plane) (x : Word) (u v w z : Bool)
    (odd : ∃ k, I.m = 2*k+1)
    (h : Bars.coded 1 I.rotations I.m p A B C D x u v w z) :
    I.joinedClaim Q k (enlarge Q p) (Hull.contract Q A) (Hull.contract Q B)
      (Hull.contract Q C) (Hull.contract Q D) x := by
  obtain ⟨hp,ha,hb,hc,hd⟩ := h
  simp only [one_mul] at hp ha hb hc hd
  have hA : |A.1| = Hull.a := by rw [ha];simp [Bars.embed,Bars.scale,Bars.horizontal_val];split <;> norm_num [Bars.a,Hull.a]
  have hB : |B.1| = Hull.b := by rw [hb];simp [Bars.embed,Bars.scale,Bars.horizontal_val];split <;> norm_num [Bars.b,Bars.H,Bars.c,Hull.b]
  have hC : |C.2| = Hull.c := by rw [hc];simp [Bars.embed,Bars.scale,Bars.vertical_val];split <;> norm_num [Bars.c,Hull.c]
  have aa : (A.1,(0:ℝ))=A := by rw [ha];simp [Bars.embed,Bars.scale,Bars.horizontal_val]
  have bb : (B.1,(0:ℝ))=B := by rw [hb];simp [Bars.embed,Bars.scale,Bars.horizontal_val]
  have cc : ((0:ℝ),C.2)=C := by rw [hc];simp [Bars.embed,Bars.scale,Bars.vertical_val]
  have hE := I.small_error x (Finset.Subset.refl _)
  have ho : (ideal I.model x I.m).val.1 = 0 := by
    obtain ⟨k,hk⟩ := odd
    rw [hk];exact odd_end _ _ _
  have aux := last_abs _ _ z ho hE
  change D = Bars.embed Bars.b (Bars.quarter (act J (walk I.model x I.m)) z) at hd
  rw [I.path] at hd
  have ht := components hE
  have g : Hull.b - 1 < Hull.b*(I.err (range I.m) x).val.1 := by
    unfold Hull.b; linarith [ht.2.1]
  have xh : |D.1| ≤ 1 := by rw [hd];exact aux.1
  have yh : |D.2| = Hull.b*(I.err (range I.m) x).val.1 := by rw [hd];exact aux.2
  have cover := Hull.physical_selection pos k pole (by rw [pole_x];norm_num) pole_pos
    hA hB hC xh yh g ht.2.2 (I.strips x p hp) I.radius_gap
  have ident : (fun q : Plane => q=(A.1,0) ∨ q=(B.1,0) ∨ q=(0,C.2) ∨
      q=(D.1,D.2) ∨ points p I.m q) = labels p I.m A B C D := by
    funext q;rw [aa,bb,cc];rfl
  dsimp only at cover
  rw [ident,enlarge_labels,concrete_factor,I.predicate x] at cover
  dsimp only [joinedClaim]
  rw [enlarge_ok pos]
  exact cover

theorem joined (k : ℕ) (p : ℕ → Plane) (A B C D : Plane) (x : Word) (u v w z : Bool)
    (odd : ∃ k, I.m = 2*k+1)
    (h : Bars.coded 1 I.rotations I.m p A B C D x u v w z) :
    I.joinedClaim 1 k p A B C D x := by
  have g (t : Plane) : Hull.contract 1 t = t := by simp [Hull.contract]
  have e : enlarge 1 p = p := funext fun i => g (p i)
  simpa only [e,g] using I.joined_dilation (by norm_num : (0:ℝ)<1) k p A B C D x u v w z odd h


theorem scale_down {Q : ℝ} (pos : 0 < Q) (R : ℝ) (x : State) :
    Hull.contract Q⁻¹ (Bars.embed (Q*R) x) = Bars.embed (1*R) x := by
  apply Prod.ext <;> dsimp only [Hull.contract,Bars.embed,Bars.scale] <;>
    rw [mul_assoc,inv_mul_cancel_left₀ pos.ne',one_mul]

theorem normalize {Q : ℝ} (pos : 0 < Q)
    (p : ℕ → Plane) (A B C D : Plane) (x : Word) (u v w z : Bool)
    (h : Bars.coded Q I.rotations I.m p A B C D x u v w z) :
    Bars.coded 1 I.rotations I.m (enlarge Q⁻¹ p)
      (Hull.contract Q⁻¹ A) (Hull.contract Q⁻¹ B) (Hull.contract Q⁻¹ C)
      (Hull.contract Q⁻¹ D) x u v w z := by
  obtain ⟨hp,ha,hb,hc,hd⟩ := h
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro j hj
    unfold enlarge
    rw [hp j hj,scale_down pos]
  · rw [ha,scale_down pos]
  · rw [hb,scale_down pos]
  · rw [hc,scale_down pos]
  · rw [hd,scale_down pos]

theorem joined_at {Q : ℝ} (pos : 0 < Q) (k : ℕ)
    (p : ℕ → Plane) (A B C D : Plane) (x : Word) (u v w z : Bool)
    (odd : ∃ k, I.m = 2*k+1)
    (h : Bars.coded Q I.rotations I.m p A B C D x u v w z) :
    I.joinedClaim Q k p A B C D x := by
  have g (t : Plane) : Hull.contract Q (Hull.contract Q⁻¹ t) = t := by
    apply Prod.ext <;> dsimp only [Hull.contract] <;> rw [mul_inv_cancel_left₀ pos.ne']
  have e : enlarge Q (enlarge Q⁻¹ p) = p := funext fun i => g (p i)
  simpa only [e,g] using I.joined_dilation pos k _ _ _ _ _ x u v w z odd
    (I.normalize pos p A B C D x u v w z h)

theorem spatial_joined {Q : ℝ} (pos : 0 < Q) (n : ℕ)
    (p : ℕ → Bars.Vertex) (A B C D : Bars.Vertex)
    (odd : ∃ k, I.m = 2*k+1) :
    Bars.Spatial pole n Q I.rotations I.m p A B C D ↔
      Bars.AllFlat n I.m p A B C D ∧
      ∃ x u v w z,
        Bars.coded Q I.rotations I.m (fun i => (p i).1) A.1 B.1 C.1 D.1 x u v w z ∧
        I.joinedClaim Q (n+1) (fun i => (p i).1) A.1 B.1 C.1 D.1 x := by
  rw [Bars.spatial_code_iff _ pole_pos.ne' _ pos]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨x,u,v,w,z,h⟩
    exact ⟨x,u,v,w,z,h,I.joined_at pos (n+1) _ _ _ _ _ x u v w z odd h⟩
  · rintro ⟨x,u,v,w,z,h,_⟩
    exact ⟨x,u,v,w,z,h⟩


theorem exact_score
    (p : ℕ → Plane) (A B C D : Plane) (x : Word) (u v w z : Bool)
    (odd : ∃ k, I.m = 2*k+1)
    (h : Bars.coded 1 I.rotations I.m p A B C D x u v w z) (hg : ok A B C D) :
    area p I.m A B C D = I.score x := by
  obtain ⟨hp,ha,hb,hc,hd⟩ := h
  simp only [one_mul] at hp ha hb hc hd
  have hA : |A.1| = Hull.a := by rw [ha];simp [Bars.embed,Bars.scale,Bars.horizontal_val];split <;> norm_num [Bars.a,Hull.a]
  have hB : |B.1| = Hull.b := by rw [hb];simp [Bars.embed,Bars.scale,Bars.horizontal_val];split <;> norm_num [Bars.b,Bars.H,Bars.c,Hull.b]
  have hC : |C.2| = Hull.c := by rw [hc];simp [Bars.embed,Bars.scale,Bars.vertical_val];split <;> norm_num [Bars.c,Hull.c]
  have hE := I.small_error x (Finset.Subset.refl _)
  have ho : (ideal I.model x I.m).val.1 = 0 := by
    obtain ⟨k,hk⟩ := odd
    rw [hk];exact odd_end _ _ _
  have aux := last_abs _ _ z ho hE
  change D = Bars.embed Bars.b (Bars.quarter (act J (walk I.model x I.m)) z) at hd
  rw [I.path] at hd
  have ht := components hE
  have g : Hull.b - 1 < Hull.b*(I.err (range I.m) x).val.1 := by
    unfold Hull.b; linarith [ht.2.1]
  have xh : |D.1| ≤ 1 := by rw [hd];exact aux.1
  have yh : |D.2| = Hull.b*(I.err (range I.m) x).val.1 := by rw [hd];exact aux.2
  have high : 225 ≤ |D.2| := by
    rw [yh]
    exact le_trans (by norm_num [Hull.b]) g.le
  have yd : |D.2| ≤ Hull.b := by
    rw [yh]
    exact mul_le_of_le_one_right (by norm_num [Hull.b]) ht.2.2
  rw [area,Hull.favourable_area hA hB hC xh high yd (I.strips x p hp) hg,yh]
  rfl

/-- Under Bars.Spatial n, compare the determinant sum to volume (n+1).
The physical dimension is n+3. This uses the correct n+1-dimensional
pole simplex both in the threshold and in the winner's exact volume. -/
theorem spatial_certificate (n : ℕ) (p : ℕ → Bars.Vertex) (A B C D : Bars.Vertex)
    (odd : ∃ k, I.m = 2*k+1)
    (sp : Bars.Spatial pole n 1 I.rotations I.m p A B C D) :
    let k := n+1
    let T := Hull.actual pole k
    let P := Hull.poleSet k T
    let W := Hull.full (Hull.poleSet k (Hull.dilate 1 T))
      (labels (fun i => (p i).1) I.m A.1 B.1 C.1 D.1)
    Bars.AllFlat n I.m p A B C D ∧
    ∃ x u v w z L R s ξ K,
      Bars.coded 1 I.rotations I.m (fun i => (p i).1) A.1 B.1 C.1 D.1 x u v w z ∧
      225 ≤ L ∧ 225 ≤ R ∧ 225 ≤ K ∧ |ξ| ≤ 1 ∧ (s=1 ∨ s= -1) ∧
      (∀ y t, W y t → Hull.scaledBlocks 1 P L R s ξ K y t) ∧
      (ok A.1 B.1 C.1 D.1 →
         (∀ y t, Hull.scaledBlocks 1 P L R s ξ K y t → W y t) ∧
         Hull.fanVol k (Hull.dilate 1 T) (Hull.stretch 1 (Hull.coneFan L R 0 Hull.c ξ K s)) =
           volume k I.m p A B C D) ∧
      (mult k * Hull.T2 I.γ <
         Hull.fanVol k (Hull.dilate 1 T) (Hull.stretch 1 (Hull.coneFan L R 0 Hull.c ξ K s)) ↔
        ok A.1 B.1 C.1 D.1 ∧ I.good x) ∧
      (mult k * Hull.T2 I.γ < volume k I.m p A B C D ↔ ok A.1 B.1 C.1 D.1 ∧ I.good x) := by
  obtain ⟨flat,x,u,v,w,z,h,claim⟩ :=
    (I.spatial_joined (by norm_num) n p A B C D odd).mp sp
  obtain ⟨L,R,s,ξ,K,l,r,top,off,sg,cover,exactHull,select⟩ := claim
  refine ⟨flat,x,u,v,w,z,L,R,s,ξ,K,h,l,r,top,off,sg,cover,?_,?_,?_⟩
  · intro good
    obtain ⟨back,vol⟩ := exactHull good
    refine ⟨back,?_⟩
    rw [volume,I.exact_score _ _ _ _ _ x u v w z odd h good,vol,one_pow,one_mul]
  · simpa only [one_pow,one_mul] using select
  · rw [volume,mul_lt_mul_iff_right₀ (mult_pos _)]
    exact I.coded_area _ _ _ _ _ x u v w z odd h

#print axioms exact_score
#print axioms spatial_certificate

#print axioms concrete_factor
#print axioms normalize
#print axioms joined_at
#print axioms spatial_joined
#print axioms joined_dilation
#print axioms joined
end Input

namespace Edge
open Codes.Graph
variable {U : Type} [Fintype U] {n m : ℕ} (G : Inc U n) {o : ℕ → Col U n} (perm : Codes.Ordered m o)

def matchesFibre (x : Word) (e : E n) (b : Bool) :=
  (enc G perm).agrees x (word G e b) ∨ (enc G perm).agrees x (fun a => -word G e b a)

theorem good_fibre {q : ℝ} (h : (enc G perm).Admissible q) (x : Word) :
    ((enc G perm).book q h).good x ↔ ∃ e b, matchesFibre G perm x e b := by
  let A := enc G perm
  constructor
  · intro g
    obtain ⟨a,ha,fit⟩ := A.lift_word x
    obtain ⟨v,hv,same⟩ := (Codes.orient_iff ha).mp ((A.checks h fit).mp g)
    obtain ⟨e,b,rfl⟩ := (models_iff G v).mp hv
    refine ⟨e,b,?_⟩
    rcases same with rfl|rfl
    · exact .inl fit
    · exact .inr fit
  · rintro ⟨e,b,fit|fit⟩
    · exact (A.checks h fit).mpr (checked G e b).2
    · have sg : Codes.Signs (fun a => -word G e b a) := by
        intro a
        rcases (checked G e b).1.1 a with z|z <;> simp [z]
      exact (A.checks h fit).mpr ((Codes.orient_iff sg).mpr
        ⟨assign G e b,assign_ok G e b,.inr rfl⟩)

theorem reversed_path (M : Model State) (x : Word) (i : ℕ) :
    walk M (fun j => !(x j)) i = M.mirror (walk M x i) := by
  induction i with
  | zero => exact (M.fixed).symm
  | succ i ih => rw [walk,walk,ih,M.conjugate]

theorem signed_return {q : ℝ} (h : (enc G perm).Admissible q)
    (x : Word) (e : E n) (b : Bool) (fit : matchesFibre G perm x e b)
    {i j : ℕ} (lt : i < j) (hj : j ≤ m) :
    let M := ((enc G perm).book q h).model
    walk M x i = walk M x j ↔ Codes.restrict o i j = D G e := by
  rcases fit with pos|neg
  · exact graph_return G perm h e b x pos lt hj
  · let M := ((enc G perm).book q h).model
    have pos : (enc G perm).agrees (fun j => !(x j)) (word G e b) := by
      intro k hk
      have z := neg k hk
      cases eq : x k <;> simp [sign,eq] at z ⊢ <;> omega
    have r := graph_return G perm h e b _ pos lt hj
    dsimp only at r
    rw [reversed_path,reversed_path] at r
    refine Iff.trans ?_ r
    constructor
    · exact fun g => congrArg M.mirror g
    · intro g
      have t := congrArg M.mirror g
      change M.mirror (M.mirror (walk M x i)) = M.mirror (M.mirror (walk M x j)) at t
      rw [M.invol,M.invol] at t
      exact t

theorem realized_return {q : ℝ} (h : (enc G perm).Admissible q)
    {Q : ℝ} (pos : 0 < Q) (p : ℕ → Plane) (A B C D' : Plane)
    (x : Word) (u v w z : Bool)
    (code : Bars.coded Q ((enc G perm).book q h).rotations m p A B C D' x u v w z)
    (e : E n) (b : Bool) (fit : matchesFibre G perm x e b)
    {i j : ℕ} (lt : i < j) (hj : j ≤ m) :
    p i = p j ↔ Codes.restrict o i j = D G e := by
  refine Iff.trans ?_ (signed_return G perm h x e b fit lt hj)
  rw [code.1 i (lt.le.trans hj),code.1 j hj]
  constructor
  · intro g
    have r := Bars.embed_inj (mul_pos pos Bars.Rpos) g
    have t := congrArg (act (bar J)) r
    rw [inverse,inverse] at t
    exact t
  · intro g
    exact congrArg (fun t => Bars.embed (Q*Bars.R₀) (act J t)) g


/-- For each physical realization, one four-simplex certificate selects
exactly the signed edge fibres with favourable auxiliary vertices. It also
identifies every collision between two actual (projected) chain labels.
The physical points lie in the plane by Bars.AllFlat. -/
theorem graph_joined {q : ℝ} (h : (enc G perm).Admissible q)
    {Q : ℝ} (pos : 0 < Q) (k : ℕ) (p : ℕ → Plane) (A B C D' : Plane)
    (x : Word) (u v w z : Bool)
    (code : Bars.coded Q ((enc G perm).book q h).rotations m p A B C D' x u v w z) :
    let I := (enc G perm).book q h
    let T := Hull.actual pole k
    let P := Hull.poleSet k T
    let W := Hull.full (Hull.poleSet k (Hull.dilate Q T)) (Input.labels p m A B C D')
    ∃ L R s ξ K, 225 ≤ L ∧ 225 ≤ R ∧ 225 ≤ K ∧ |ξ| ≤ 1 ∧ (s=1 ∨ s= -1) ∧
      (∀ y t, W y t → Hull.scaledBlocks Q P L R s ξ K y t) ∧
      (Input.ok A B C D' →
         (∀ y t, Hull.scaledBlocks Q P L R s ξ K y t → W y t) ∧
         Hull.fanVol k (Hull.dilate Q T) (Hull.stretch Q (Hull.coneFan L R 0 Hull.c ξ K s)) =
           Q^(k+2) * (mult k * I.score x)) ∧
      (Q^(k+2) * (mult k * Hull.T2 I.γ) <
         Hull.fanVol k (Hull.dilate Q T) (Hull.stretch Q (Hull.coneFan L R 0 Hull.c ξ K s)) ↔
        Input.ok A B C D' ∧ ∃ e b, matchesFibre G perm x e b ∧
          ∀ i j, i < j → j ≤ m → (p i = p j ↔ Codes.restrict o i j = D G e)) := by
  let I := (enc G perm).book q h
  obtain ⟨L,R,s,ξ,K,l,r,top,off,sg,cover,exactHull,select⟩ :=
    I.joined_at pos k p A B C D' x u v w z (enc G perm).odd code
  refine ⟨L,R,s,ξ,K,l,r,top,off,sg,cover,exactHull,?_⟩
  refine select.trans (and_congr_right (fun _ => ?_))
  refine (good_fibre G perm h x).trans ?_
  constructor
  · rintro ⟨e,b,fit⟩
    exact ⟨e,b,fit,fun _ _ lt hj =>
      realized_return G perm h pos p A B C D' x u v w z code e b fit lt hj⟩
  · rintro ⟨e,b,fit,_⟩
    exact ⟨e,b,fit⟩


theorem flat_zero {d : ℕ} {a b : Bars.Vertex}
    (fa : Bars.flat d a) (fb : Bars.flat d b) :
    Bars.spatialDist d a b = 0 ↔ a.1=b.1 := by
  rw [Bars.flat_dist fa fb]
  constructor
  · intro h
    have e := square a.1 b.1
    rw [h] at e
    apply Prod.ext
    · nlinarith only [e,sq_nonneg (a.1.2-b.1.2)]
    · nlinarith only [e,sq_nonneg (a.1.1-b.1.1)]
  · intro h
    rw [h]
    exact ambient.self _

/-- An end-to-end determinant and collision certificate for a realization
specified by its actual radial and tree bars, in the chosen spatial gauge.
The tests for distance zero are on the physical vertices and axes.
The total is exact on favourable shapes, and is a cover sum otherwise. -/
theorem graph_spatial_joined {q : ℝ} (h : (enc G perm).Admissible q)
    {Q : ℝ} (pos : 0 < Q) (d : ℕ) (p : ℕ → Bars.Vertex) (A B C D' : Bars.Vertex)
    (sp : Bars.Spatial pole d Q ((enc G perm).book q h).rotations m p A B C D') :
    let I := (enc G perm).book q h
    let k := d+1
    let T := Hull.actual pole k
    let P := Hull.poleSet k T
    let W := Hull.full (Hull.poleSet k (Hull.dilate Q T))
      (Input.labels (fun i => (p i).1) m A.1 B.1 C.1 D'.1)
    Bars.AllFlat d m p A B C D' ∧
    ∃ x u v w z L R s ξ K,
      Bars.coded Q I.rotations m (fun i => (p i).1) A.1 B.1 C.1 D'.1 x u v w z ∧
      225 ≤ L ∧ 225 ≤ R ∧ 225 ≤ K ∧ |ξ| ≤ 1 ∧ (s=1 ∨ s= -1) ∧
      (∀ y t, W y t → Hull.scaledBlocks Q P L R s ξ K y t) ∧
      (Input.ok A.1 B.1 C.1 D'.1 →
         (∀ y t, Hull.scaledBlocks Q P L R s ξ K y t → W y t) ∧
         Hull.fanVol k (Hull.dilate Q T) (Hull.stretch Q (Hull.coneFan L R 0 Hull.c ξ K s)) =
           Q^(d+3) * (mult k * I.score x)) ∧
      (Q^(d+3) * (mult k * Hull.T2 I.γ) <
         Hull.fanVol k (Hull.dilate Q T) (Hull.stretch Q (Hull.coneFan L R 0 Hull.c ξ K s)) ↔
        Input.ok A.1 B.1 C.1 D'.1 ∧ ∃ e b, matchesFibre G perm x e b ∧
          ∀ i j, i < j → j ≤ m →
            (Bars.spatialDist d (p i) (p j) = 0 ↔ Codes.restrict o i j = D G e)) := by
  obtain ⟨flat,x,u,v,w,z,code⟩ := (Bars.spatial_code_iff _ pole_pos.ne' _ pos _ _ _ _ _ _ _).mp sp
  obtain ⟨L,R,s,ξ,K,l,r,top,off,sg,cover,exactHull,select⟩ :=
    graph_joined G perm h pos (d+1) _ _ _ _ _ x u v w z code
  refine ⟨flat,x,u,v,w,z,L,R,s,ξ,K,code,l,r,top,off,sg,cover,exactHull,?_⟩
  refine select.trans (and_congr_right (fun _ => ?_))
  constructor
  · rintro ⟨e,b,fit,pairs⟩
    exact ⟨e,b,fit,fun i j lt hj =>
      (flat_zero (flat.1 i (lt.le.trans hj)) (flat.1 j hj)).trans (pairs i j lt hj)⟩
  · rintro ⟨e,b,fit,pairs⟩
    exact ⟨e,b,fit,fun i j lt hj =>
      (flat_zero (flat.1 i (lt.le.trans hj)) (flat.1 j hj)).symm.trans (pairs i j lt hj)⟩

#print axioms flat_zero
#print axioms graph_spatial_joined

#print axioms graph_joined
#print axioms good_fibre
#print axioms signed_return
#print axioms realized_return
end Edge

end
end SignedWalk.Circle.Radix
