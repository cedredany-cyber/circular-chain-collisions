import SerialDegree
import DTreeCount
import Polynomial

/-!
Physical data and bit lengths for the same all-orders instance as the
classification theorem. This is a size statement for the binary output.
It does not charge arithmetic work or implement a graph search.
-/
namespace SignedWalk.Circle.Radix.Serial
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
open Codes.Graph IntegerBars

/-- Fixed transverse dimension k. The positive integer scale and threshold
are common to every ordering. The bound is an arithmetic polynomial in the
input vertex and edge counts. The same enumeration of endpoint pairs is
used for each ordering. -/
theorem polynomial (k : ℕ) :
    ∃ c t : ℕ, ∀ {U : Type} [Fintype U] {n : ℕ} (H : Inc U n), Simple H →
    let m := Fintype.card (Col U n)
    let L := Size.poly (Fintype.card U) (n+1) c
    ∃ (q : ℚ) (Q : ℕ) (T : ℤ)
        (ha : ∀ (o : ℕ → Col U n) (ho : Codes.Ordered m o), (Edge.enc H ho).Admissible q),
      0 < Q ∧ 0 < T ∧ Q ≤ 2^L ∧
      (∀ (o : ℕ → Col U n) (ho : Codes.Ordered m o),
        let I := (Edge.enc H ho).book q (ha o ho)
        let P := graph I k Q
        Rescaled I k Q ∧ Size.FitsAll I k Q L t ∧
        Correct I k Q T P ∧
        (∀ tail, decode (encode P ++ tail) = some (P,tail)) ∧
        (encode P).length ≤ factor k c t * (1 + Fintype.card U + (n+1))^6 ∧
        (∀ (R : Physical.Raw k m), Direct.Valid Q pole R →
          Physical.Along R Q I.rotations → ((T:ℝ) < Physical.rawVol R ↔
            ∃ e, Physical.Band H ho (ha o ho) Q e R)) ∧
        (∀ e, ∃ f : Fintype (Physical.Orbits H ho (ha o ho) k Q e), @Fintype.card _ f = 16)) ∧
      ∀ S : E n → Prop, LinearForest H S ↔
        ∃ (o : ℕ → Col U n) (ho : Codes.Ordered m o),
          Physical.fullPattern H ho (ha o ho) k Q S := by
  obtain ⟨c,t,uniform⟩ := Physical.polynomial_classification k
  refine ⟨c,t,?_⟩
  intro U inst n H hs
  obtain ⟨q,Q,T,ha,hQ,hT,hb,all,patterns⟩ := uniform H hs
  refine ⟨q,Q,T,ha,hQ,hT,hb,?_,patterns⟩
  intro o ho
  obtain ⟨hr,fit,ht,_,_,bands,counting⟩ := all o ho
  let I := (Edge.enc H ho).book q (ha o ho)
  have he : number I k Q = (T:ℝ) := ht
  have hm : I.m = Census.steps (Fintype.card U) (n+1) := Census.letters U n
  have cor := graph_correct fit
  rw [he] at cor
  refine ⟨hr,fit,cor,decode_append _,?_,bands,counting⟩
  have le : (encode (graph I k Q)).length ≤
      graphCost k I.m (Size.poly (Fintype.card U) (n+1) c) t := graph_bound fit hb
  rw [hm] at le
  exact le.trans (degree_six k c t _ _)

#print axioms polynomial

open scoped Classical

theorem bar_count (k m : ℕ) :
    count k m = (k+2)*(k+m+6) - (k+3).choose 2 :=
  DTree.card_bar k m

/-- Semantic lookup by the two public vertex indices. The exact length
in the recovered packet is the physical distance from the input table. -/
theorem lookup {I : Input} {k Q : ℕ} {P : Packet} {T : ℝ} (h : Correct I k Q T P)
    (x y : DTree.Node k I.m) (n : ℕ) :
    (⟨DTree.rank x,DTree.rank y,n⟩ : Bar) ∈ P.bars ↔
      DTree.Oriented x y ∧ DTree.distance Q I.rotations x y = n := by
  rw [h.weighted]
  constructor
  · rintro ⟨⟨⟨a,b⟩,hab⟩,hx,hy,hw⟩
    have ex : x=a := DTree.rank_inj hx
    have ey : y=b := DTree.rank_inj hy
    subst a; subst b
    exact ⟨hab,hw.symm⟩
  · rintro ⟨hxy,he⟩
    exact ⟨⟨(x,y),hxy⟩,rfl,rfl,he.symm⟩

/-- The suffix can itself be another packet. The recovered record has
the exact number of bars, and no repeated ordered endpoint pair. -/
theorem decoded_instance {I : Input} {k Q ℓ t : ℕ} (h : Size.FitsAll I k Q ℓ t)
    (tail : Bits) :
    ∃ P, decode (encode (graph I k Q) ++ tail) = some (P,tail) ∧
      P.dim = k+2 ∧ P.vertices = k+I.m+6 ∧ P.steps = I.m ∧ P.scale = Q ∧
      (P.threshold:ℝ) = number I k Q ∧
      P.bars.length = (k+2)*(k+I.m+6) - (k+3).choose 2 ∧
      (P.bars.map ends).Nodup ∧
      ∀ (x y : DTree.Node k I.m) (n : ℕ),
      (⟨DTree.rank x,DTree.rank y,n⟩ : Bar) ∈ P.bars ↔
        DTree.Oriented x y ∧ DTree.distance Q I.rotations x y = n := by
  have hc := graph_correct h
  exact ⟨_,decode_append _ _,hc.dim,hc.vertices,hc.steps,hc.scale,hc.threshold,
    hc.bars.trans (bar_count k I.m),hc.once,lookup hc⟩

#print axioms lookup
#print axioms decoded_instance

end
end SignedWalk.Circle.Radix.Serial

