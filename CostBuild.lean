import CostPacket
namespace SignedWalk.Circle.Radix.Size.Work
set_option autoImplicit false
set_option maxHeartbeats 2600000

open scoped Classical
open Codes.Graph IntegerBars Physical
noncomputable section

/-- K counts the explicit input, the step labels and the row indices. -/
def K (N h : ℕ) := 1+N+h+Census.steps N h+Census.forms N h
def total {V C W : Type} (A : Code V C W) {k c H : ℕ} (b : Bank k c H) :=
  charge A k c H b + (Serial.encode (packet A b)).length

theorem k_bound (N h : ℕ) : K N h ≤ 161*(1+N+h)^2 := by
  obtain ⟨hl,hr⟩ := Serial.counts_bound N h
  have hn := Nat.le_mul_of_pos_left (1+N+h) (show 0 < 1+N+h by omega)
  unfold K
  unfold Serial.magnitude at *
  rw [pow_two] at *
  omega

variable {U : Type} [Fintype U] {n : ℕ} (G : Inc U n)
local notation "M" => Fintype.card (Col U n)
local notation "O" => ℕ → Col U n

lemma hpos {o : O} (ho : Codes.Ordered M o) : 0 < (Edge.enc G ho).m := by
  rw [(Census.counts U n G ho).1,Census.steps];omega

lemma same_inputs {o p : O} (ho : Codes.Ordered M o) (hp : Codes.Ordered M p)
    (k c H : ℕ) (b : Bank k c H) :
    (chosen (Edge.enc G ho):ℝ) / Dstar (Edge.enc G ho) =
      (chosen (Edge.enc G hp):ℝ) / Dstar (Edge.enc G hp) ∧
    unitQ (Edge.enc G ho) c = unitQ (Edge.enc G hp) c ∧
    outputT (Edge.enc G ho) b = outputT (Edge.enc G hp) b := by
  simp only [chosen,rounds,Dstar,den,unitQ,Q,ec,E,outputT,gnum,Jn,Code.core,Code.aux,
    List.length_append,List.length_map,Edge.enc,Code.make]
  exact ⟨trivial,trivial,trivial⟩

theorem build (k : ℕ) :
    ∃ c H t : ℕ, ∃ b : Bank k c H, ∀ {U : Type} [Fintype U] {n : ℕ} (G : Inc U n), Simple G →
    let m := Fintype.card (Col U n)
    let v := Fintype.card U
    let B := costFactor k c H + Serial.factor k c t
    ∃ (q : ℝ) (u : ℕ) (T : ℤ)
        (ha : ∀ (o : ℕ → Col U n) (ho : Codes.Ordered m o), (Edge.enc G ho).Admissible q),
      0 < u ∧ 0 < T ∧
      (∀ (o : ℕ → Col U n) (ho : Codes.Ordered m o),
        let A := Edge.enc G ho
        let I := A.book q (ha o ho)
        let P := packet A b
        unitQ A c = u ∧ (outputT A b).val = T ∧
        Serial.Correct I k u T P ∧
        (∀ tail, Serial.decode (Serial.encode P ++ tail) = some (P,tail)) ∧
        (Serial.encode P).length ≤ Serial.factor k c t * (1+v+(n+1))^6 ∧
        total A b ≤ B * (K v (n+1))^6 ∧
        total A b ≤ B * 161^6 * (1+v+(n+1))^12 ∧
        (∀ (R : Raw k m), Direct.Valid u pole R → Along R u I.rotations →
          ((T:ℝ) < rawVol R ↔ ∃ e, Band G ho (ha o ho) u e R)) ∧
        (∀ e, ∃ f : Fintype (Orbits G ho (ha o ho) k u e), @Fintype.card _ f = 16)) ∧
      ∀ S : Codes.Graph.E n → Prop, LinearForest G S ↔
      ∃ (o : ℕ → Col U n) (ho : Codes.Ordered m o), fullPattern G ho (ha o ho) k u S := by
  obtain ⟨c,H,⟨b⟩⟩ := bank_exists k
  obtain ⟨t,ht⟩ := stockBound (stock k)
  refine ⟨c,H,t,b,?_⟩
  intro U inst n G g
  have empty : LinearForest G (fun _ => False) := by
    refine ⟨fun u => (Fintype.equivFin U u).val,?_,fun _ h => False.elim h⟩
    exact fun _ _ he => (Fintype.equivFin U).injective (Fin.ext he)
  obtain ⟨p,hp,_⟩ := (patterns g _).mp empty
  let A₀ := Edge.enc G hp
  let q := (chosen A₀:ℝ) / Dstar A₀
  let u := unitQ A₀ c
  let T := (outputT A₀ b).val
  have ha (o : ℕ → Col U n) (ho : Codes.Ordered (Fintype.card (Col U n)) o) :
      (Edge.enc G ho).Admissible q := by
    change (Edge.enc G ho).Admissible ((chosen (Edge.enc G hp):ℝ)/Dstar (Edge.enc G hp))
    rw [←(same_inputs G ho hp k c H b).1]
    exact (admissible _ (hpos G ho)).2
  have hr := valid A₀ (hpos G hp) b
  have hu : 0 < u := hr.scale
  have pos : (0:ℝ) < u := Nat.cast_pos.mpr hu
  have hT : 0 < T := by
    have hh := hr.positive.2.2.2.2
    rw [←(generate A₀ b (hpos G hp)).2.1.2] at hh
    exact Int.cast_pos.mp hh
  refine ⟨q,u,T,ha,hu,hT,?_,fun S => ?_⟩
  · intro o ho
    let A := Edge.enc G ho
    have hm := hpos G ho
    let I := A.book q (ha o ho)
    have ih : I = instanceOf A hm := by
      have aux (r s : ℝ) (er : r = s) (h : A.Admissible r) (j : A.Admissible s) :
          A.book r h = A.book s j := by cases er;rfl
      exact aux _ _ (same_inputs G ho hp k c H b).1.symm _ _
    have eq : unitQ A c = u := (same_inputs G ho hp k c H b).2.1
    have et : (outputT A b).val = T := congrArg Op.val (same_inputs G ho hp k c H b).2.2
    have eph : Serial.number I k u = (T:ℝ) := by
      rw [ih,←eq,←et];exact (generate A b hm).2.1.2.symm
    have hg : packet A b = Serial.graph I k u := by rw [ih,←eq];exact packet_eq A b hm
    have rs : Rescaled I k u := by rw [ih,←eq];exact valid A hm b
    have hc : u ≤ 2^Size.poly (Fintype.card U) (n+1) c := by
      have e : L A c = Size.poly (Fintype.card U) (n+1) c := by
        unfold L rotCost A
        rw [(Census.counts U n G ho).1,(Census.counts U n G ho).2];rfl
      rw [←eq,←e]
      exact qBound A (E_bound A _ (admissible A hm).1)
    have fit := fits_all I rs hc ht
    have cor := Serial.graph_correct fit
    rw [eph,←hg] at cor
    have le : (Serial.encode (packet A b)).length ≤
        Serial.factor k c t * (1+Fintype.card U+(n+1))^6 := by
      rw [hg]
      have h := Serial.graph_bound fit hc
      have hm' : I.m = Census.steps (Fintype.card U) (n+1) := Census.letters U n
      refine h.trans ?_
      rw [hm']
      exact Serial.degree_six _ _ _ _ _
    let z := K (Fintype.card U) (n+1)
    have hsz : size A ≤ z := by
      unfold size A z K
      rw [(Census.counts U n G ho).1,(Census.counts U n G ho).2]
      omega
    have hi : 1+Fintype.card U+(n+1) ≤ z := by unfold z K;omega
    let B := costFactor k c H + Serial.factor k c t
    have hb : total A b ≤ B*z^6 := by
      unfold B total
      rw [Nat.add_mul]
      exact Nat.add_le_add ((sixth A hm k c H b).trans (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left hsz 6))) (le.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hi 6)))
    refine ⟨eq,et,cor,Serial.decode_append _,le,hb,?_,?_,count_orbits G ho (ha o ho) k pos⟩
    · exact hb.trans ((Nat.mul_le_mul_left B (Nat.pow_le_pow_left (k_bound _ _) 6)).trans
        (le_of_eq (by ring)))
    · intro R hv hbar
      have hth : stretch u k (Hull.T2 I.γ) = (T:ℝ) := eph
      rw [← all_bands G ho (ha o ho) pos R hv,← hth]
      exact ⟨fun l => ⟨hbar,l⟩,fun a => a.2⟩
  · rw [patterns g S]
    apply exists_congr
    intro o
    have eqv (ho : Codes.Ordered (Fintype.card (Col U n)) o) :=
      (Edge.realized G ho (ha o ho) S).symm.trans (full_iff G ho (ha o ho) pos k S).symm
    exact ⟨fun ⟨ho,l⟩ => ⟨ho,(eqv ho).mp l⟩,fun ⟨ho,l⟩ => ⟨ho,(eqv ho).mpr l⟩⟩
#print axioms k_bound
#print axioms same_inputs
#print axioms build
end

end SignedWalk.Circle.Radix.Size.Work

