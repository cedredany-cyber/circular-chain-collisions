import CostMachine
import CostPrelude
import SizeScale
namespace SignedWalk.Circle.Radix.Size.Work
set_option autoImplicit false
set_option maxHeartbeats 2600000

open Op IntegerBars

def scaleOp (c D e : ℕ) := mul (mul (lit c) (lit e)) (mul (lit D) (lit D))
def barOp (D : ℕ) (u v : ℤ) := mul (mul (lit D) (lit D)) (mul (lit u) (lit v))
def levelOp (k c D e g : ℕ) (a b : ℤ) :=
  mul ((scaleOp c D e).rep (k+1))
    (mul (lit e) (Op.sub (mul (lit a) (mul (lit D) (lit D)))
                     (mul (lit b) (mul (lit g) (lit g)))))

def cap (k : ℕ) := 8*(k+1)+16
def Certified (k w : ℕ) (x : Op) :=
  x.trace.length ≤ cap k ∧ ∀ z ∈ x.trace, |z| ≤ 2^((w+1)*cap k)
lemma certified {w k : ℕ} (x : Op) (h : x.loads w) (hc : x.nodes ≤ cap k) :
    Certified k w x := by
  refine ⟨by rw [len];exact hc,fun z hz => (bound x w h z hz).trans ?_⟩
  exact pow_le_pow_right₀ (by decide) (Nat.mul_le_mul_left _ hc)

theorem post_steps {k c D e g w : ℕ} {a b : ℤ} (hc : c ≤ 2^w) (hD : D ≤ 2^w)
    (he : e ≤ 2^w) (hg : g ≤ 2^w) (ha : |a| ≤ 2^w) (hb : |b| ≤ 2^w) :
    Certified k w (scaleOp c D e) ∧ Certified k w (levelOp k c D e g a b) ∧
    ∀ x y : ℤ, |x| ≤ 2^w → |y| ≤ 2^w → Certified k w (barOp D x y) := by
  have load {x : ℕ} (h : x ≤ 2^w) : loads w (lit x) := by
    rw [loads,abs_of_nonneg (Int.natCast_nonneg _)]
    exact_mod_cast h
  have hs : loads w (scaleOp c D e) := ⟨⟨load hc,load he⟩,load hD,load hD⟩
  have ht : loads w (levelOp k c D e g a b) :=
    ⟨rep_load hs _,load he,⟨ha,load hD,load hD⟩,hb,load hg,load hg⟩
  refine ⟨certified _ hs ?_,certified _ ht ?_,fun x y hx hy =>
    certified _ ⟨⟨load hD,load hD⟩,hx,hy⟩ ?_⟩ <;>
      simp only [scaleOp,levelOp,barOp,nodes,rep_count,cap] <;> omega

noncomputable section
variable {V C W : Type} (A : Code V C W)
def gnum := 128*128^A.aux.length
def ec := E A (chosen A)
def pre (c H : ℕ) := c + H + rotCost A + 2*rounds A + 4
def unitQ (c : ℕ) := Q A c (ec A)
lemma scale_value (c : ℕ) :
    (scaleOp c (den A) (ec A)).val = unitQ A c := by
  simp [scaleOp,val,unitQ,Q,pow_two]

theorem level_value (k c : ℕ) (a b : ℤ) (ha : (c:ℝ)*headT k = a)
    (hb : (c:ℝ)*slope k = b) {q : ℝ} (h : A.Admissible q) :
    ((levelOp k c (den A) (ec A) (gnum A) a b).val:ℝ) =
      (unitQ A c:ℝ)^(k+2)*threshold (A.book q h) k := by
  simp only [levelOp,val,rep_eval,scale_value]
  push_cast
  rw [←ha,←hb,tr,show (↑(gnum A) : ℝ) = _ from (gamma A h).symm,pow_succ _ (k+1)]
  unfold unitQ Q
  push_cast
  ring

lemma bar_value (c : ℕ) (x y : ℝ) (u v : ℤ) (hu : (c:ℝ)*x = u) (hv : (ec A:ℝ)*y = v) :
    ((barOp (den A) u v).val:ℝ) = (unitQ A c:ℝ)*x*y := by
  simp only [barOp,val]
  push_cast
  rw [←hu,←hv]
  unfold unitQ Q
  push_cast
  ring

def Fixed (k c H : ℕ) := 0 < c ∧
  ∀ x ∈ stock k, ∃ z : ℤ, (c:ℝ)*x = z ∧ |z| ≤ 2^H

theorem fixed_exists (k : ℕ) : ∃ c H, Fixed k c H := by
  obtain ⟨c,hc,h⟩ := clear_list _ (fixedRat k)
  obtain ⟨H,hH⟩ := stockBound ((stock k).map (fun x => |(c:ℝ)*x|))
  refine ⟨c,H,hc,fun x hx => ?_⟩
  obtain ⟨z,hz⟩ := h _ hx
  have hh : |(c:ℝ)*x| ≤ 2^H := hH _ (List.mem_map.mpr ⟨x,hx,rfl⟩)
  rw [hz] at hh
  exact ⟨z,hz,by exact_mod_cast hh⟩

theorem inputs (hm : 0 < A.m) (c H : ℕ) :
    let w := pre A c H
    c ≤ 2^w ∧ den A ≤ 2^w ∧ 2*ec A ≤ 2^w ∧ gnum A ≤ 2^w ∧ H ≤ w ∧ 2*rounds A ≤ w := by
  have ae := E_bound A _ (admissible A hm).1
  have hu : A.aux.length ≤ Jn A := by simp [Jn]
  have ag : gnum A ≤ 2^rounds A := by
    rw [gnum,←pow_succ',show 128=(2:ℕ)^7 by decide,←pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by unfold rounds width;omega)
  have he : 2*ec A ≤ 2^(rotCost A+1) := by
    rw [pow_succ']; exact Nat.mul_le_mul_left 2 ae
  unfold pre
  refine ⟨Nat.lt_two_pow_self.le.trans ?_,(den_bound A).trans ?_,he.trans ?_,ag.trans ?_,?_,?_⟩ <;>
    first | exact Nat.pow_le_pow_right (by decide) (by unfold rounds width;omega) | omega
#print axioms post_steps
#print axioms level_value
#print axioms bar_value
#print axioms fixed_exists
#print axioms inputs
end

end SignedWalk.Circle.Radix.Size.Work

