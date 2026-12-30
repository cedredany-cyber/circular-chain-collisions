import SizeBound
import CollisionTheorem

namespace SignedWalk.Circle.Radix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Physical
open Codes.Graph IntegerBars
/-- Fixed transverse dimension k. The constants c and t are independent of
the input graph, and the same polynomial bounds every permutation.
Here Fits b x means x is a positive integer at most 2^b. -/
theorem polynomial_classification (k : ℕ) :
    ∃ c t : ℕ, ∀ {U : Type} [Fintype U] {n : ℕ} (G : Inc U n), Simple G →
    let M := Fintype.card (Col U n)
    let L := Size.poly (Fintype.card U) (n+1) c
    ∃ (q : ℚ) (Q : ℕ) (T : ℤ)
        (ha : ∀ (o : ℕ → Col U n) (ho : Codes.Ordered M o), (Edge.enc G ho).Admissible q),
      0 < Q ∧ 0 < T ∧ Q ≤ 2^L ∧
      (∀ (o : ℕ → Col U n) (ho : Codes.Ordered M o),
        let I := (Edge.enc G ho).book q (ha o ho)
        let W := fun e => stretch Q k (Edge.score G ho q e)
        Rescaled I k Q ∧ Size.FitsAll I k Q L t ∧ stretch Q k (Hull.T2 I.γ) = T ∧
        Function.Injective W ∧
        (∀ (p : ℕ → Col U n) (hp : Codes.Ordered M p) e,
          W e = stretch Q k (Edge.score G hp q e)) ∧
        (∀ (R : Raw k M), Direct.Valid Q pole R → Along R Q I.rotations →
          ((T:ℝ) < rawVol R ↔ ∃ e, Band G ho (ha o ho) Q e R)) ∧
        (∀ e, ∃ f : Fintype (Orbits G ho (ha o ho) k Q e), @Fintype.card _ f = 16)) ∧
      ∀ S : E n → Prop, LinearForest G S ↔
      ∃ (o : ℕ → Col U n) (ho : Codes.Ordered M o), fullPattern G ho (ha o ho) k Q S := by
  classical
  obtain ⟨c,hc,hC⟩ := clear_list _ (Size.fixedRat k)
  obtain ⟨t,hUp⟩ := Size.stockBound (Size.stock k)
  refine ⟨c,t,?_⟩
  intro U inst n G g
  have empty : LinearForest G (fun _ => False) := by
    refine ⟨fun u => (Fintype.equivFin U u).val,?_,fun _ h => False.elim h⟩
    exact fun _ _ he => (Fintype.equivFin U).injective (Fin.ext he)
  obtain ⟨p,hp,_⟩ := (patterns g _).mp empty
  have hm : 0 < (Edge.enc G hp).m := by
    rw [(Census.counts U n G hp).1,Census.steps];omega
  obtain ⟨q,hq,Q,T,hQ,hT,sc,allH⟩ := Size.uniform (Edge.enc G hp) hm k c hc hC
  have eq : Size.L (Edge.enc G hp) c = Size.poly (Fintype.card U) (n+1) c := by
    rw [Size.L,Size.rotCost,(Census.counts U n G hp).1,(Census.counts U n G hp).2]
    rfl
  rw [eq] at sc
  let ha (o : ℕ → Col U n) (ho : Codes.Ordered (Fintype.card (Col U n)) o) :
      (Edge.enc G ho).Admissible q := reorder_admissible (Edge.enc G hp) o ho hq
  have pos : (0:ℝ) < Q := Nat.cast_pos.mpr hQ
  refine ⟨q,Q,T,ha,hQ,hT,sc,?_,fun S => ?_⟩
  · intro o ho
    let I := (Edge.enc G ho).book q (ha o ho)
    have ht : stretch Q k (Hull.T2 I.γ) = T := (allH o ho).2
    refine ⟨(allH o ho).1,Size.fits_all I (allH o ho).1 sc hUp,ht,?_,?_,?_,count_orbits G ho (ha o ho) k pos⟩
    · intro e f eq
      exact (Edge.scores G ho (ha o ho) e f).mp ((stretch_inj pos k).mp eq)
    · intro p hp e
      exact congrArg (stretch Q k) (same_score G ho hp e)
    · intro R hv hb
      rw [← all_bands G ho (ha o ho) pos R hv,← ht]
      exact ⟨fun l => ⟨hb,l⟩,fun a => a.2⟩
  · rw [patterns g S]
    apply exists_congr
    intro o
    have eqv (ho : Codes.Ordered (Fintype.card (Col U n)) o) :=
      (Edge.realized G ho (ha o ho) S).symm.trans (full_iff G ho (ha o ho) pos k S).symm
    exact ⟨fun ⟨ho,l⟩ => ⟨ho,(eqv ho).mp l⟩,fun ⟨ho,l⟩ => ⟨ho,(eqv ho).mpr l⟩⟩

#print axioms polynomial_classification

end Physical

end
end SignedWalk.Circle.Radix
