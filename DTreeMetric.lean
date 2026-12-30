import DTreeConstruction

/-!
The length metric on the d-tree gives exactly the unrestricted (unpinned)
physical equations. No diagonal, reversed edge or duplicate root label is
needed. The equivalence at the end preserves actual placements.
-/
namespace SignedWalk.Circle.Radix.DTree
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
open Physical
variable {k m : ℕ} {Q : ℝ}

lemma gap_comm (x y : Vertex k) : gap x y = gap y x := by
  rw [gap,gap,Direct.sd_eq,Direct.sd_eq y x,Direct.comm x y,add_comm]

lemma gap_sq (x y : Vertex k) : gap x y ^ 2 = Direct.sd x y := by
  apply Real.sq_sqrt
  unfold Direct.sd Direct.ip
  exact add_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (Bars.dot_pos _ _)

lemma root_gap (m : ℕ) (hQ : 0 < Q) (i : Fin (k+1)) :
    gap (Direct.anchor Q pole none) (Direct.anchor Q pole (some i)) =
    Q * radial k (root m) := by
  cases k with
  | zero =>
    rw [gap_planar, Circle.symm]
    exact Bars.radius (mul_pos hQ Bars.Rpos).le J
  | succ k =>
    rw [gap_pole]
    have h := (Bars.liftV pole pole_pos.ne' k hQ (Bars.embed (Q*Bars.R₀) J)
      (extend (0 : Fin (k+1) → ℝ))).mpr
      ⟨Bars.radius (mul_pos hQ Bars.Rpos).le J,fun j hj => by simp [extend]⟩
    exact h i.val (by omega)

lemma polar_inner (Q : ℝ) (i j : Fin (k+1)) :
    Direct.ip (Direct.anchor Q pole (some i)) (Direct.anchor Q pole (some j)) =
      (Q*Bars.H)^2 * Bars.dot k (Bars.simplex pole k i.val) (Bars.simplex pole k j.val) := by
  have aux (n : ℕ) (hn : n ≤ k) :
      Bars.dot n (Direct.extend (fun l : Fin k => Q*Bars.H*Bars.simplex pole k i.val l.val))
        (Bars.simplex pole k j.val) =
      Q*Bars.H * Bars.dot n (Bars.simplex pole k i.val) (Bars.simplex pole k j.val) := by
    induction n with
    | zero => simp [Bars.dot]
    | succ n ih =>
      rw [Bars.dot,ih (by omega),Bars.dot]
      simp only [Direct.extend,dite_eq_left (show n < k by omega)]
      ring
  rw [Direct.pole_ip]
  simp only [Direct.anchor,aux k le_rfl]
  ring

lemma polar_gap (hQ : 0 < Q) (i j : Fin (k+1)) (h : i.val < j.val) :
    gap (Direct.anchor Q pole (some i)) (Direct.anchor Q pole (some j)) =
      Q*(252*Bars.segment IntegerBars.ω (k-1) i.val j.val) := by
  cases k with
  | zero => omega
  | succ k =>
    change _ = Q * (Bars.H * Bars.segment pole k i.val j.val)
    apply Bars.sq_nonneg_eq
      (a := gap (Direct.anchor Q pole (some i)) (Direct.anchor Q pole (some j)))
      (b := Q * (Bars.H * Bars.segment pole k i.val j.val))
      (Real.sqrt_nonneg _) (mul_nonneg hQ.le
      (mul_nonneg Bars.Hpos.le (Real.sqrt_nonneg _)))
    rw [gap_sq,Direct.sd_eq,polar_inner,polar_inner,polar_inner,
      Bars.simplex_unit,Bars.simplex_unit,mul_pow Q (Bars.H * _),mul_pow Bars.H,Bars.segment_sq]
    ring

def position (P : Raw k m) : Node k m → Vertex k
  | .inl i => P.refs (some i)
  | .inr u => P.point u

def realize (f : Node k m → Vertex k) : Raw k m :=
  ⟨fun i => match i with
    | none => f (.inr (root m))
    | some j => f (.inl j),
   fun u => f (.inr u)⟩

def Measured (f : Node k m → Vertex k) (Q : ℝ) (rot : ℕ → State) :=
  ∀ e : Bar k m, gap (f e.val.1) (f e.val.2) = length Q rot e

lemma all_spokes {P : Raw k m} {rot : ℕ → State} (h : Along P Q rot)
    (u : Ix m) (i : Fin (k+1)) :
    gap (P.point u) (P.refs (some i)) = Q*radial k u := by
  obtain ⟨_,hv,ha,hb,hc,hd,_⟩ := h
  rcases u with j|j
  · exact hv j.val (by omega) i
  · fin_cases j
    · exact ha i
    · exact hb i
    · exact hc i
    · exact hd i

lemma measured_of {P : Raw k m} {rot : ℕ → State} (hQ : 0 < Q)
    (hv : Direct.Valid Q pole P) (ha : Along P Q rot) :
    Measured (position P) Q rot := by
  rintro ⟨⟨i|u,j|v⟩,he⟩
  · change gap (P.refs (some i)) (P.refs (some j)) =
      Q*(252*Bars.segment IntegerBars.ω (k-1) i.val j.val)
    rw [← polar_gap hQ i j he,gap,gap,hv]
  · exact (gap_comm _ _).trans (all_spokes ha v i)
  · exact False.elim he
  · obtain ⟨_,_,_,_,_,_,hs,hA,hB,hC,hD⟩ := ha
    rcases (branch u v).mp he with
      ⟨l,hl,rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact hs l hl
    · exact hA
    · exact hB
    · exact hC
    · exact hD

lemma spoke_of {P : Raw k m} {rot : ℕ → State} (h : Measured (position P) Q rot)
    (u : Ix m) (i : Fin (k+1)) :
    gap (P.point u) (P.refs (some i)) = Q*radial k u :=
  (gap_comm _ _).trans (h ⟨(.inl i,.inr u),trivial⟩)

lemma along_of {P : Raw k m} {rot : ℕ → State}
    (hr : P.point (root m) = P.refs none) (h : Measured (position P) Q rot) :
    Along P Q rot := by
  refine ⟨hr,fun i hi => spoke_of h (idx m i hi),spoke_of h (.inr 0),
    spoke_of h (.inr 1),spoke_of h (.inr 2),spoke_of h (.inr 3),?_,?_,?_,?_,?_⟩
  · intro i hi
    exact h ⟨(.inr (idx m i hi.le),.inr (idx m (i+1) hi)),
      (branch _ _).mpr (.inl ⟨i,hi,rfl,rfl⟩)⟩
  · exact h ⟨(.inr (root m),.inr (.inr 0)),⟨by simp [root,idx],rfl⟩⟩
  · exact h ⟨(.inr (root m),.inr (.inr 1)),⟨by simp [root,idx],rfl⟩⟩
  · exact h ⟨(.inr (.inr 0),.inr (.inr 2)),⟨by simp [root,idx],rfl⟩⟩
  · exact h ⟨(.inr (idx m m le_rfl),.inr (.inr 3)),⟨by simp [root,idx],rfl⟩⟩

lemma valid_of {P : Raw k m} {rot : ℕ → State} (hQ : 0 < Q)
    (hr : P.point (root m) = P.refs none) (h : Measured (position P) Q rot) :
    Direct.Valid Q pole P := by
  have h0 (i : Fin (k+1)) :
      gap (P.refs none) (P.refs (some i)) =
      gap (Direct.anchor Q pole none) (Direct.anchor Q pole (some i)) := by
    rw [← hr,spoke_of h,root_gap m hQ i]
  have h1 (i j : Fin (k+1)) (hij : i.val < j.val) :
      gap (P.refs (some i)) (P.refs (some j)) =
      gap (Direct.anchor Q pole (some i)) (Direct.anchor Q pole (some j)) := by
    rw [polar_gap hQ i j hij]
    exact h ⟨(.inl i,.inl j),hij⟩
  intro i j
  rw [← gap_sq,← gap_sq]
  congr 1
  rcases i with _|i <;> rcases j with _|j
  · simp [gap,Direct.sd_zero]
  · exact h0 j
  · rw [gap_comm,gap_comm (Direct.anchor _ _ _),h0 i]
  · rcases lt_trichotomy i.val j.val with hlt|heq|hgt
    · exact h1 _ _ hlt
    · rw [Fin.ext heq]; simp [gap,Direct.sd_zero]
    · rw [gap_comm,gap_comm (Direct.anchor _ _ _),h1 _ _ hgt]

theorem measured_iff {P : Raw k m} {rot : ℕ → State} (hQ : 0 < Q) :
    (Direct.Valid Q pole P ∧ Along P Q rot) ↔
      P.point (root m) = P.refs none ∧ Measured (position P) Q rot :=
  ⟨fun ⟨hv,ha⟩ => ⟨ha.1,measured_of hQ hv ha⟩,
   fun ⟨hr,hm⟩ => ⟨valid_of hQ hr hm,along_of hr hm⟩⟩

lemma position_realize (f : Node k m → Vertex k) : position (realize f) = f := by
  funext x; cases x <;> rfl

lemma realize_position (P : Raw k m) (hr : P.point (root m) = P.refs none) :
    realize (position P) = P := by
  have he : (realize (position P)).refs = P.refs := by
    funext j
    cases j
    · exact hr
    · rfl
  change Direct.Raw.mk (realize (position P)).refs P.point = P
  rw [he]

/-- Passing between actual vertex positions and the redundant anchor
representation introduces no choice of orientation, scaling or position. -/
def placementEquiv (k m : ℕ) (hQ : 0 < Q) (rot : ℕ → State) :
    {f : Node k m → Vertex k // Measured f Q rot} ≃
      {P : Raw k m // Direct.Valid Q pole P ∧ Along P Q rot} where
  toFun f := ⟨realize f.val,(measured_iff hQ).mpr
    ⟨rfl,by rw [position_realize]; exact f.property⟩⟩
  invFun P := ⟨position P.val,((measured_iff hQ).mp P.property).2⟩
  left_inv f := Subtype.ext (position_realize _)
  right_inv P := Subtype.ext (realize_position _ P.property.2.1)

#print axioms polar_gap
#print axioms root_gap
#print axioms measured_iff
#print axioms placementEquiv
end
end SignedWalk.Circle.Radix.DTree

