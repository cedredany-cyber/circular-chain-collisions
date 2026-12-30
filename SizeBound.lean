import SizeScale
import BitRotCode
import Census
namespace SignedWalk.Circle.Radix.Size
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
open IntegerBars
variable {V C W : Type} (A : Code V C W)


def poly (N h c : ℕ) :=
  let m := Codes.Graph.Census.steps N h
  let j := Codes.Graph.Census.forms N h
  c + (61+4*m+14*j)*(1+8*j) + (20+m+7*j)*2

theorem uniform (hm : 0 < A.m) (k c : ℕ) (hc : 0 < c)
    (hC : ∀ x ∈ stock k, Integral (c*x)) :
    ∃ (q : ℚ) (hq : A.Admissible q) (u : ℕ) (T : ℤ),
      0 < u ∧ 0 < T ∧ u ≤ 2^L A c ∧
      ∀ (o' : ℕ → Codes.Label V C) (h' : Codes.Ordered A.m o'),
        let I := (reorder A o' h').book q (reorder_admissible A o' h' hq)
        Rescaled I k u ∧ (u:ℝ)^(k+2)*threshold I k = T := by
  obtain ⟨p,hp,ha⟩ := rounded A hm
  let q : ℚ := (p:ℚ)/Dstar A
  have heq : (q:ℝ) = (p:ℝ)/Dstar A := by simp [q]
  have hq : A.Admissible q := heq.symm ▸ ha
  obtain ⟨b,hb,hb',bar⟩ := chord_bits A p hp ha
  have bard : ∀ i < A.m, Integral ((b:ℝ)* Bars.chord ((A.book q hq).rotations i)) := by
    simpa only [Code.book,heq] using bar
  have hQ := rescale A k c b hc hb hC hq bard
  obtain ⟨T,hT⟩ := hQ.bound
  have ht := hQ.positive.2.2.2.2
  rw [hT] at ht
  refine ⟨q,hq,Q A c b,T,hQ.scale,Int.cast_pos.mp ht,qBound A hb',?_⟩
  intro o' h'
  refine ⟨reorder_rescaled A o' h' hq hQ,?_⟩
  dsimp only [threshold]
  rw [reorder_gamma]
  exact hT
#print axioms uniform


end
end SignedWalk.Circle.Radix.Size
