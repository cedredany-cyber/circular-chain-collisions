/-
Transfer the integer threshold to the scaled enclosing simplices.
-/
import IntegerBarsScale
import HullScale

namespace SignedWalk.Circle.Radix.IntegerBars
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
open Hull Finset

lemma truncation (k : ℕ) :
    Hull.factor k (actual ω k) = Hull.factor k (scaledPoles ω k 252) := by
  unfold Hull.factor poleVolume
  rw [actual_det,scaled_det]

/-- k is the transverse dimension. All drawings p,A,B,C,D are given in
normalized coordinates and then physically scaled by Q. In the favourable
case the covering fan is exact. In all cases comparison of its determinant
sum with the integer threshold is equivalent to the encoded test. -/
theorem integer_hull (I : Input) (k : ℕ) {Q : ℕ} (hQ : 0 < Q) {T : ℤ}
    (ht : (Q:ℝ)^(k+2)*threshold I k = T) (odd : ∃ j, I.m=2*j+1)
    {p : ℕ → Plane} {A B C D : Plane} {x : Word} {u v w z : Bool}
    (h : Bars.coded 1 I.rotations I.m p A B C D x u v w z) :
    let M := actual ω k
    let P := poleSet k M
    let S := fun q : Plane => q=(A.1,0) ∨ q=(B.1,0) ∨ q=(0,C.2) ∨ q=(D.1,D.2) ∨ Input.points p I.m q
    let W := full (poleSet k (dilate Q M)) (image Q S)
    ∃ L R s g K, 225 ≤ L ∧ 225 ≤ R ∧ 225 ≤ K ∧ |g| ≤ 1 ∧ (s=1 ∨ s= -1) ∧
      (∀ a b, W a b → scaledBlocks Q P L R s g K a b) ∧
      (Input.ok A B C D → (∀ a b, scaledBlocks Q P L R s g K a b → W a b) ∧
         fanVol k (dilate Q M) (stretch Q (coneFan L R 0 c g K s)) =
           (Q:ℝ)^(k+2) * (Hull.factor k M *
             ((a+b)*(c+b*(I.err (range I.m) x).val.1)/2))) ∧
      (T < fanVol k (dilate Q M) (stretch Q (coneFan L R 0 c g K s)) ↔
        Input.ok A B C D ∧ I.good x) := by
  dsimp only
  obtain ⟨hp,ha,hb,hc,hd⟩ := h
  simp only [one_mul] at hp ha hb hc hd
  have hA : |A.1| = Hull.a := by
    rw [ha];simp [Bars.embed,Bars.scale,Bars.horizontal_val]; split <;> norm_num [Bars.a,Hull.a]
  have hB : |B.1| = Hull.b := by
    rw [hb];simp [Bars.embed,Bars.scale,Bars.horizontal_val]
    split <;> norm_num [Bars.b,Bars.H,Bars.c,Hull.b]
  have hC : |C.2| = Hull.c := by
    rw [hc];simp [Bars.embed,Bars.scale,Bars.vertical_val]; split <;> norm_num [Bars.c,Hull.c]

  have hE := I.small_error x (Finset.Subset.refl _)
  have ho : (ideal I.model x I.m).val.1 = 0 := by
    obtain ⟨j,hj⟩ := odd
    rw [hj];exact odd_end _ _ _
  have aux := Input.last_abs _ _ z ho hE
  change D = Bars.embed Bars.b (Bars.quarter (act J (walk I.model x I.m)) z) at hd
  rw [I.path] at hd
  have cmp := Input.components hE
  have g : Hull.b - 1 < Hull.b*(I.err (range I.m) x).val.1 := by
    unfold Hull.b; linarith [cmp.2.1]
  have xh : |D.1| ≤ 1 := by rw [hd];exact aux.1
  have yh : |D.2| = Hull.b*(I.err (range I.m) x).val.1 := by rw [hd];exact aux.2
  have cond : (Q:ℝ)^(k+2)*(Hull.factor k (actual ω k) * T2 I.γ) = T := by
    rw [truncation]
    exact ht
  have hi := physical_selection (Nat.cast_pos.mpr hQ) k ω omega_signs.1 omega_signs.2
    hA hB hC xh yh g cmp.2.2 (I.strips x p hp) I.radius_gap
  dsimp only at hi
  rw [← cond,← I.predicate]
  exact hi

#print axioms integer_hull
end
end SignedWalk.Circle.Radix.IntegerBars
