import HullCenter
import HullSectors
namespace SignedWalk.Circle.Hull
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000

/-!
For each drawing the conclusion supplies four actual joined simplices.
Their union covers the full convex hull. In the favourable case it
equals the hull. Intersections lie in explicit hyperplanes, using
join_boundary and join_horizontal. No numerical hull computation enters.
-/
variable {P : Vec → Prop} {L R K s v : ℝ} {x : Plane} {y : Vec}

def blocks (P : Vec → Prop) (L R s v K : ℝ) (x : Plane) (y : Vec) :=
  (simplexJoin P (-L,0) (0,s*c) x y ∨ simplexJoin P (R,0) (0,s*c) x y) ∨
  (simplexJoin P (-L,0) (v,-s*K) x y ∨ simplexJoin P (R,0) (v,-s*K) x y)

theorem blocks_four (l : 0 < L) (r : 0 < R) (k : 0 < K) (sg : s=1 ∨ s= -1)
    (zero : vHull P noVec) :
    four P L R 0 c v K s x y ↔ blocks P L R s v K x y := by
  have neg : -s=1 ∨ -s= -1 := by rcases sg with rfl|rfl <;> simp
  have ct : 0 < c := by norm_num [c]
  have lt : 0 < L+0 := by linarith
  have rt : 0 < 0+R := by linarith
  rw [four,sector_simplex sg lt ct (.inr rfl) zero,sector_simplex sg rt ct (.inl rfl) zero,
      sector_simplex neg lt k (.inr rfl) zero,sector_simplex neg rt k (.inl rfl) zero]
  simp [blocks]

theorem intersection_vertical (l : 0 < L) (r : 0 < R) (k : 0 < K) (sg : s=1 ∨ s= -1)
    (zero : vHull P noVec)
    (left : simplexJoin P (-L,0) (v,s*K) x y)
    (right : simplexJoin P (R,0) (v,s*K) x y) : K*x.1=v*(s*x.2) := by
  apply join_boundary l.le r.le k (P:=P) (y:=y)
  · rw [sector_simplex sg (by linarith) k (.inr rfl) zero,zero_sub]
    exact left
  · rw [sector_simplex sg (by linarith) k (.inl rfl) zero,sub_zero]
    exact right

theorem intersection_horizontal (l : 0 < L) (r : 0 < R) (k : 0 < K) (sg : s=1 ∨ s= -1)
    (zero : vHull P noVec)
    (upper : simplexJoin P (-L,0) (0,s*c) x y ∨ simplexJoin P (R,0) (0,s*c) x y)
    (lower : simplexJoin P (-L,0) (v,-s*K) x y ∨ simplexJoin P (R,0) (v,-s*K) x y) :
    x.2=0 := by
  have neg : -s=1 ∨ -s= -1 := by rcases sg with rfl|rfl <;> simp
  have ct : 0 < c := by norm_num [c]
  have ul : Join P (Triangle L 0 0 c s) x y ∨ Join P (Triangle 0 R 0 c s) x y := by
    rw [sector_simplex sg (by linarith) ct (.inr rfl) zero,
        sector_simplex sg (by linarith) ct (.inl rfl) zero,zero_sub,sub_zero]
    exact upper
  have dl : Join P (Triangle L 0 v K (-s)) x y ∨ Join P (Triangle 0 R v K (-s)) x y := by
    rw [sector_simplex neg (by linarith) k (.inr rfl) zero,
        sector_simplex neg (by linarith) k (.inl rfl) zero,zero_sub,sub_zero]
    exact lower
  rcases ul with j|j <;> rcases dl with i|i <;> exact join_horizontal sg j i

/-- Four explicit simplices, a rigorous cover, equality when favourable
and the exact comparison of their determinant sum with the threshold. -/
theorem geometric_selection (k : ℕ) (w : State)
    (wc : w.val.1 < 0) (ws : 0 < w.val.2)
    {A B C X Y z γ : ℝ} {V : Plane → Prop}
    (ha : |A| = a) (hb : |B| = b) (hc : |C| = c)
    (xd : |X| ≤ 1) (height : |Y| = b*z) (high : b-1 < b*z) (up : z ≤ 1)
    (vs : ∀ p, V p → strip p) (small : b*γ^2 < 8) :
    let poles' := actual w k
    let P := poleSet k poles'
    let S := vertices A B C X Y V
    ∃ L R s v K, 225 ≤ L ∧ 225 ≤ R ∧ 225 ≤ K ∧ |v| ≤ 1 ∧ (s=1 ∨ s= -1) ∧
      (∀ x y, full P S x y → blocks P L R s v K x y) ∧
      (favourable A B C Y →
         (∀ x y, blocks P L R s v K x y → full P S x y) ∧
         fanVol k poles' (coneFan L R 0 c v K s) =
           factor k poles' * ((a+b)*(c+b*z)/2)) ∧
      (factor k poles' * T2 γ < fanVol k poles' (coneFan L R 0 c v K s) ↔
        favourable A B C Y ∧ 1-γ^2/8 < z) := by
  dsimp only
  have lo : 225 ≤ |Y| := by rw [height]; exact le_trans (by norm_num [b]) high.le
  have hi : |Y| ≤ b := by rw [height];exact mul_le_of_le_one_right (by norm_num [b]) up
  have nd := actual_ne w wc ws k
  have zero := center w wc k
  have orig : hull (vertices A B C X Y V) noPoint := .vertex (.inl rfl)
  by_cases good : favourable A B C Y
  · obtain ⟨L,R,s,l,r,sg,eq,vol⟩ :=
      scaled_favourable k (actual w k) ha hb hc xd lo hi vs good
    have same (x : Plane) (y : Vec) : full (poleSet k (actual w k)) (vertices A B C X Y V) x y ↔
        blocks (poleSet k (actual w k)) L R s X |Y| x y :=
      (lift_exact (by linarith) (by linarith) orig zero eq).trans
        (blocks_four (by linarith) (by linarith) (by linarith) sg zero)
    refine ⟨L,R,s,X,|Y|,l,r,lo,xd,sg,fun x y => (same x y).mp,?_,?_⟩
    · intro _
      refine ⟨fun x y => (same x y).mpr,?_⟩
      rw [vol,favourable_area ha hb hc xd lo hi vs good,height]
    · rw [vol]
      exact factor_selection k (actual w k) nd ha hb hc xd height high up vs small
  · obtain ⟨L,R,s,v,K,l,r,hk,vx,sg,cover,vol⟩ :=
      scaled_unfavourable k (actual w k) nd small ha hb hc xd lo hi vs good
    refine ⟨L,R,s,v,K,l,r,hk,vx,sg,?_,fun h => False.elim (good h),?_⟩
    · intro x y h
      exact (blocks_four (by linarith) (by linarith) (by linarith) sg zero).mp
        (lift_cover (by linarith) (by linarith) orig zero cover h)
    · exact iff_of_false (not_lt.mpr vol.le) (fun h => good h.1)

#print axioms blocks_four
#print axioms intersection_vertical
#print axioms intersection_horizontal
#print axioms geometric_selection
end
end SignedWalk.Circle.Hull
