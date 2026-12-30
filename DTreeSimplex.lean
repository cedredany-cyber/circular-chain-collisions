import DTreeFlex

/-!
For each oriented tree edge u→v, the vectors at v pointing from the poles
and u to v are linearly independent. This is the nondegeneracy of the
root simplex as well as of every subsequent attached simplex.
-/
namespace SignedWalk.Circle.Radix.DTree
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
open Physical Direct.Flex
variable {k m : ℕ} {Q : ℝ}

abbrev Around (k : ℕ) := Option (Fin (k+1))

def pairing (v : Vertex k) : Vertex k →ₗ[ℝ] ℝ where
  toFun w := Direct.ip w v
  map_add' x y := Direct.addL x y v
  map_smul' a x := Direct.smulL a x v

lemma independent (g : Around k → Vertex k)
    (h : ∀ w, (∀ i, Direct.ip (g i) w = 0) → w = 0) :
    LinearIndependent ℝ g := by
  let L : Vertex k →ₗ[ℝ] (Around k → ℝ) :=
    { toFun := fun w i => Direct.ip (g i) w
      map_add' := fun x y => funext (fun i => Direct.addR (g i) x y)
      map_smul' := fun a x => funext (fun i => Direct.smulR a (g i) x) }
  have hi : Function.Injective L :=
    LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr
      (fun w hw => h w (fun i => congrFun hw i)))
  have he : Module.finrank ℝ (Vertex k) = Module.finrank ℝ (Around k → ℝ) := by
    simp only [Vertex,Plane,Around,Module.finrank_prod,Module.finrank_pi,
      Module.finrank_self,Fintype.card_fin,Fintype.card_option]
    omega
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mp hi
  rw [Fintype.linearIndependent_iff]
  intro a ha i
  obtain ⟨w,hw⟩ := hs (fun j => if j = i then 1 else 0)
  have hew (j : Around k) : pairing w (g j) = if j = i then 1 else 0 := congrFun hw j
  have hh := congrArg (pairing w) ha
  simpa only [map_sum,map_smul,hew,smul_eq_mul,mul_ite,mul_one,mul_zero,
    Finset.sum_ite_eq',ite_eq_left (Finset.mem_univ _),map_zero] using hh

open Bars in
lemma planar_det {p : Ix m → Vertex k} {t : ℕ → State} (hQ : 0 < Q)
    (ht : ∀ i < m, (t i).val.2 ≠ 0)
    (hp : Along (Direct.fixed Q pole p) Q t) {u v : Ix m}
    (huv : Direct.Flex.tree m u v) : Bars.det (p u).1 (p v).1 ≠ 0 := by
  obtain ⟨hf,ha,hb,hc,hd⟩ := fixed_bar hQ hp
  have hR := mul_pos hQ Rpos
  have hA := mul_pos hQ apos
  have hB := mul_pos hQ bpos
  rcases huv with ⟨i,hi,rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have hh := chain_det hR hf ht hi
    simp only [chain,dite_eq_left hi.le,dite_eq_left (show i+1 ≤ m from hi)] at hh
    exact hh
  · have hh := right_det hR hA (L := Q*(373*a/c)) (mul_nonneg hQ.le (by norm_num [a,c]))
      (by unfold R₀ a H c; ring) (hf.2.1 0 (Nat.zero_le _)) ha
    simpa only [chain,dite_eq_left (Nat.zero_le _)] using hh
  · have hh := right_det hR hB (L := Q*(348*H/c)) (mul_nonneg hQ.le (by norm_num [H,c]))
      (by unfold R₀ b a H c; ring) (hf.2.1 0 (Nat.zero_le _)) hb
    simpa only [chain,dite_eq_left (Nat.zero_le _)] using hh
  · exact right_det hA (mul_pos hQ cpos) (L := Q*365) (mul_nonneg hQ.le (by norm_num))
      (by unfold a c; ring) ha.1 hc
  · have hh := right_det hR hB (L := Q*(348*H/c)) (mul_nonneg hQ.le (by norm_num [H,c]))
      (by unfold R₀ b a H c; ring) (hf.2.1 m le_rfl) hd
    simpa only [chain,dite_eq_left (le_refl m)] using hh

/-- The neighbours supporting v consist of its parent u and all poles. -/
def base (k : ℕ) (u : Ix m) : Around k → Node k m
  | none => .inr u
  | some i => .inl i

theorem independent_directions {t : ℕ → State} (hQ : 0 < Q)
    (ht : ∀ i < m, (t i).val.2 ≠ 0) {f : Node k m → Vertex k}
    (hm : Measured f Q t) {u v : Ix m}
    (he : Oriented (k:=k) (.inr u) (.inr v)) :
    LinearIndependent ℝ (fun i => f (.inr v) - f (base k u i)) := by
  obtain ⟨hv,ha⟩ := (realize_iff hQ _ _).mpr hm
  obtain ⟨g,hg,hb⟩ := Direct.normalize_anchors Q pole (realize f).refs hv
  obtain ⟨L,_,hl⟩ := hg.linear
  let p := fun z : Ix m => g (f (.inr z))
  have hr : Direct.Related (realize f) (Direct.fixed Q pole p) :=
    ⟨g,hg,hb,fun _ => rfl⟩
  have hp := along_invariant Q t hr ha
  have hn := planar_det hQ ht hp ((branch u v).mp he)
  apply independent
  intro w hw
  have hfirst (i : Around k) :
      first (g (f (.inr v))) (g (f (base k u i))) (L w) 0 := by
    have hh : first (f (.inr v)) (f (base k u i)) w 0 := by
      rw [first,sub_zero]
      exact hw i
    simpa only [map_zero] using (first_iff hg hl _ _ _ _).mpr hh
  have htang : (L w).2 = 0 ∧ Bars.tangent (p v).1 (L w).1 := by
    apply tangent hQ pole_pos.ne'
    intro i
    rw [← hb (some i)]
    exact hfirst (some i)
  have hz : L w = 0 := child (reversed (hfirst none)) hn rfl htang
  apply Direct.definite
  rw [← polarize hg hl w w,hz,Direct.zeroL]

theorem simplex (I : Input) (hQ : 0 < Q) {f : Node k I.m → Vertex k}
    (hm : Measured f Q I.rotations) (v : Ix I.m) (hv : v ≠ root I.m) :
    LinearIndependent ℝ (fun i => f (.inr v) - f (base k (parent v) i)) :=
  independent_directions hQ (fun i hi => (nondegenerate I i hi).ne') hm ⟨hv,rfl⟩

#print axioms independent_directions
#print axioms simplex
end
end SignedWalk.Circle.Radix.DTree

