/-
Rational coordinates and simultaneous integer scaling of the encoded framework.
-/
import Encoder
import BarsPoles
import HullPoles

namespace SignedWalk.Circle.Radix.IntegerBars
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000

def Rational (x : ℝ) : Prop := ∃ u : ℚ, x = (u:ℝ)
def Integral (x : ℝ) : Prop := ∃ z : ℤ, x = (z:ℝ)
def Point (x : State) : Prop := Rational x.val.1 ∧ Rational x.val.2
def Lift (x : State) : Prop := ∃ y : State, Point y ∧ x = y*y
variable {x y : ℝ}

lemma rat_cast (q : ℚ) : Rational (q:ℝ) := ⟨q,rfl⟩
lemma rat_nat (n : ℕ) : Rational (n:ℝ) := ⟨n,by simp⟩
lemma rat_one : Rational 1 := ⟨1,by norm_num⟩
lemma rat_two : Rational 2 := ⟨2,by norm_num⟩
lemma rat_zero : Rational 0 := ⟨0,by norm_num⟩

lemma Rational.add (hx : Rational x) (hy : Rational y) : Rational (x+y) := by
  obtain ⟨q,rfl⟩ := hx
  obtain ⟨r,rfl⟩ := hy
  exact ⟨q+r,by simp⟩
lemma Rational.sub (hx : Rational x) (hy : Rational y) : Rational (x-y) := by
  obtain ⟨q,rfl⟩ := hx
  obtain ⟨r,rfl⟩ := hy
  exact ⟨q-r,by simp⟩
lemma Rational.mul (hx : Rational x) (hy : Rational y) : Rational (x*y) := by
  obtain ⟨q,rfl⟩ := hx
  obtain ⟨r,rfl⟩ := hy
  exact ⟨q*r,by simp⟩
lemma Rational.div (hx : Rational x) (hy : Rational y) : Rational (x/y) := by
  obtain ⟨q,rfl⟩ := hx
  obtain ⟨r,rfl⟩ := hy
  exact ⟨q/r,by simp⟩
lemma Rational.neg (hx : Rational x) : Rational (-x) := by
  obtain ⟨q,rfl⟩ := hx
  exact ⟨-q,by simp⟩
lemma Rational.pow (hx : Rational x) (n : ℕ) : Rational (x^n) := by
  obtain ⟨q,rfl⟩ := hx
  exact ⟨q^n,by simp⟩
lemma Rational.abs (hx : Rational x) : Rational |x| := by
  rcases le_total x 0 with h|h
  · rw [abs_of_nonpos h]; exact hx.neg
  · rw [abs_of_nonneg h]; exact hx

lemma Point.mul {a b : State} (ha : Point a) (hb : Point b) : Point (a*b) := by
  change Point (act a b)
  exact ⟨(ha.1.mul hb.1).sub (ha.2.mul hb.2),(ha.2.mul hb.1).add (ha.1.mul hb.2)⟩
lemma Point.inv {a : State} (ha : Point a) : Point (a⁻¹) := by
  change Point (bar a)
  exact ⟨ha.1,ha.2.neg⟩
lemma Point.pow {a : State} (ha : Point a) (n : ℕ) : Point (a^n) := by
  induction n with
  | zero =>
    rw [pow_zero]
    change Point start
    exact ⟨rat_one,rat_zero⟩
  | succ n ih => rw [pow_succ]; exact ih.mul ha
lemma Point.zpow {a : State} (ha : Point a) (n : ℤ) : Point (a^n) := by
  cases n with
  | ofNat n => simpa using ha.pow n
  | negSucc n => exact (ha.pow (n+1)).inv

lemma Lift.mul {a b : State} (ha : Lift a) (hb : Lift b) : Lift (a*b) := by
  obtain ⟨x,hx,rfl⟩ := ha
  obtain ⟨y,hy,rfl⟩ := hb
  exact ⟨x*y,hx.mul hy,mul_mul_mul_comm x x y y⟩
lemma Lift.zpow {a : State} (ha : Lift a) (n : ℤ) : Lift (a^n) := by
  obtain ⟨x,hx,rfl⟩ := ha
  exact ⟨x^n,hx.zpow n,mul_zpow x x n⟩

lemma Lift.chord {a : State} (ha : Lift a) : Rational (Bars.chord a) := by
  obtain ⟨x,hx,rfl⟩ := ha
  change Rational (Bars.chord (act x x))
  rw [Bars.half_chord]
  exact rat_two.mul hx.2.abs

lemma half_point (hx : Rational x) : Point (Radix.half x) := by
  have hd := rat_one.add (hx.pow 2)
  exact ⟨(rat_one.sub (hx.pow 2)).div hd,(rat_two.mul hx).div hd⟩

lemma turn_lift (hx : Rational x) : Lift (turn x) := ⟨Radix.half x,half_point hx,rfl⟩
lemma initial (q : ℝ) : J*offset q = turn q := by
  unfold offset
  rw [mul_left_comm,mul_inv_cancel,mul_one]
lemma step_lift (l : List ℤ) {a : State} (ha : Lift a) (hx : Rational x) :
    Lift (step x l a) := by
  induction l generalizing x with
  | nil => exact ha
  | cons n l ih =>
    rw [step]
    exact ((turn_lift hx).zpow n).mul (ih (hx.div ⟨128,by norm_num⟩))

variable {V C W : Type} (A : Code V C W)
lemma rat_s : Rational A.s :=
  rat_one.div ((Rational.mul ⟨1000000,by norm_num⟩) ((rat_nat A.m).add rat_one))
lemma after_rat {α : Type} (l : List α) (hx : Rational x) : Rational (after x l) := by
  induction l generalizing x with
  | nil => exact hx
  | cons _ l ih => exact ih (hx.div ⟨128,by norm_num⟩)

theorem encoded_lift (q : ℚ) (hq : A.Admissible q) (i : ℕ) :
    Lift ((A.book q hq).rotations i) := by
  change Lift (step A.s ((A.book q hq).rows.map (valAt i)) (J * offset (q:ℝ)))
  rw [initial]
  exact step_lift _ (turn_lift (rat_cast q)) (rat_s A)

theorem encoded_length (q : ℚ) (hq : A.Admissible q) (i : ℕ) :
    Rational (Bars.R₀ * Bars.chord ((A.book q hq).rotations i)) :=
  Rational.mul ⟨240*252/275,by norm_num [Bars.R₀,Bars.a,Bars.H,Bars.c]⟩
    (encoded_lift A q hq i).chord

def ω := turn (1/2)

lemma omega_value : ω.val = ((-7/25:ℝ), (24/25:ℝ)) := by
  change (act (Radix.half (1/2)) (Radix.half (1/2))).val = _
  norm_num [act,Radix.half]
lemma omega_signs : ω.val.1<0 ∧ 0 < ω.val.2 := by rw [omega_value]; norm_num
lemma omega_coords : Point ω := by
  unfold Point
  rw [omega_value]
  exact ⟨⟨-7/25,by norm_num⟩,⟨24/25,by norm_num⟩⟩
lemma omega_chord : Bars.chord ω = 8/5 := by
  change Bars.chord (act (Radix.half (1/2)) (Radix.half (1/2)))=_
  rw [Bars.half_chord]
  norm_num [Radix.half]

theorem pole_coords (k i j : ℕ) : Rational (Hull.scaledPoles ω k 252 i j) := by
  apply Rational.mul ⟨252,by norm_num⟩
  have ha (n : ℕ) : Rational (Bars.simplex ω (n+1) i j) := by
    induction n with
    | zero =>
      rw [Bars.simplex]
      split
      · exact rat_one.neg
      · exact rat_one
    | succ n ih =>
      rw [Bars.simplex]
      split
      · unfold Bars.apex; split
        · exact rat_one
        · exact rat_zero
      · unfold Bars.base; split
        · exact omega_coords.1
        · exact omega_coords.2.mul ih
  cases k with
  | zero => exact rat_zero
  | succ k => exact ha k

theorem pole_length (k : ℕ) {i j : ℕ} (h : i < j) (hj : j ≤ k+1) :
    Rational (252 * Bars.segment ω k i j) := by
  rw [Bars.all_segments _ _ h hj,omega_chord]
  apply Rational.mul ⟨252,by norm_num⟩
  apply (omega_coords.2.abs.pow _).mul
  split
  · exact rat_two
  · exact ⟨8/5,by norm_num⟩

lemma fact_rat (k : ℕ) : Rational (Hull.fac k) := by
  induction k with
  | zero => exact rat_one
  | succ k ih =>
    rw [Hull.fac]
    exact ((rat_nat k).add rat_one).mul ih

lemma det_rat (k : ℕ) : Rational (Hull.lap k (Hull.poles k (Bars.simplex ω k))) := by
  have h (n : ℕ) : Rational (Hull.lap (n+1) (Hull.poles (n+1) (Bars.simplex ω (n+1)))) := by
    induction n with
    | zero => exact ⟨2,by norm_num [Hull.lap,Hull.alt,Hull.poles,Bars.simplex]⟩
    | succ n ih =>
      rw [Hull.poles_step]
      exact ((rat_one.sub omega_coords.1).mul (omega_coords.2.pow _)).mul ih
  cases k with
  | zero => exact rat_one
  | succ k => exact h k

theorem factor_rat (k : ℕ) : Rational (Hull.factor k (Hull.scaledPoles ω k 252)) := by
  unfold Hull.factor Hull.poleVolume Hull.binom2
  rw [Hull.scaled_det]
  have h252 : Rational 252 := ⟨252,by norm_num⟩
  exact (((h252.pow k).mul (det_rat k)).abs.div (fact_rat k)).div
    ((((rat_nat k).add rat_two).mul ((rat_nat k).add rat_one)).div rat_two)

def threshold (I : Input) (k : ℕ) := Hull.factor k (Hull.scaledPoles ω k 252) * Hull.T2 I.γ

theorem threshold_rat (q : ℚ) (hq : A.Admissible q) (k : ℕ) :
    Rational (threshold (A.book q hq) k) := by
  have hg : Rational (A.book q hq).γ :=
    Rational.mul ⟨128,by norm_num⟩ (after_rat A.core (rat_s A))
  have ha : Rational Hull.a := ⟨240,by norm_num [Hull.a]⟩
  have hb : Rational Hull.b := ⟨252^2/275,by norm_num [Hull.b]⟩
  have hc : Rational Hull.c := ⟨275,by norm_num [Hull.c]⟩
  exact (factor_rat k).mul (((ha.add hb).mul
    (hc.add (hb.mul (rat_one.sub ((hg.pow 2).div ⟨8,by norm_num⟩))))).div rat_two)

lemma Integral.mul (hx : Integral x) (hy : Integral y) : Integral (x*y) := by
  obtain ⟨q,rfl⟩ := hx
  obtain ⟨r,rfl⟩ := hy
  exact ⟨q*r,by simp⟩
lemma integral_nat (n : ℕ) : Integral (n:ℝ) := ⟨n,by simp⟩
lemma denom (hx : Rational x) : ∃ n : ℕ, 0 < n ∧ Integral (n*x) := by
  obtain ⟨q,rfl⟩ := hx
  refine ⟨q.den,q.den_pos,q.num,?_⟩
  have hn : (0:ℝ) < q.den := Nat.cast_pos.mpr q.den_pos
  rw [Rat.cast_def,mul_div_cancel₀ _ hn.ne']

lemma clear_list (xs : List ℝ) (h : ∀ x ∈ xs, Rational x) :
    ∃ Q : ℕ, 0 < Q ∧ ∀ x ∈ xs, Integral (Q*x) := by
  induction xs with
  | nil => exact ⟨1,by omega,by simp⟩
  | cons a xs ih =>
    obtain ⟨n,hn,ha⟩ := denom (h a (by simp))
    obtain ⟨m,hm,hx⟩ := ih (fun x hx => h _ (List.mem_cons_of_mem _ hx))
    refine ⟨n*m,Nat.mul_pos hn hm,?_⟩
    intro x hmem
    rw [Nat.cast_mul]
    rcases List.mem_cons.mp hmem with he|hs
    · subst x
      rw [mul_comm (n:ℝ),mul_assoc]
      exact (integral_nat m).mul ha
    · rw [mul_assoc]
      exact (integral_nat n).mul (hx x hs)

/-- Fixed radial, auxiliary and pole-to-vertex lengths for both dimensions. -/
def constants : List ℝ :=
  [Bars.a,Bars.b,Bars.c,Bars.R₀,365,373*Bars.a/Bars.c,348*Bars.H/Bars.c,
   348,373*Bars.H/Bars.c,373,365*Bars.H/Bars.c,Bars.H]

lemma constants_rat : ∀ x ∈ constants, Rational x := by
  intro x hx
  simp only [constants,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨240,by norm_num [Bars.a]⟩
  · exact ⟨252^2/275,by norm_num [Bars.b,Bars.H,Bars.c]⟩
  · exact ⟨275,by norm_num [Bars.c]⟩
  · exact ⟨240*252/275,by norm_num [Bars.R₀,Bars.a,Bars.H,Bars.c]⟩
  · exact ⟨365,by norm_num⟩
  · exact ⟨373*240/275,by norm_num [Bars.a,Bars.c]⟩
  · exact ⟨348*252/275,by norm_num [Bars.H,Bars.c]⟩
  · exact ⟨348,by norm_num⟩
  · exact ⟨373*252/275,by norm_num [Bars.H,Bars.c]⟩
  · exact ⟨373,by norm_num⟩
  · exact ⟨365*252/275,by norm_num [Bars.H,Bars.c]⟩
  · exact ⟨252,by norm_num [Bars.H]⟩

def polar (k : ℕ) (u : ℝ) : List ℝ := (List.range (k+1)).map
  (fun n => 252 * (|ω.val.2|^n * u))
lemma polar_rat (k : ℕ) {u : ℝ} (hu : Rational u) : ∀ x ∈ polar k u, Rational x := by
  intro x hx
  obtain ⟨n,_,rfl⟩ := List.mem_map.mp hx
  exact Rational.mul ⟨252,by norm_num⟩ ((omega_coords.2.abs.pow n).mul hu)

def lengths (I : Input) (k : ℕ) : List ℝ :=
  (threshold I k :: constants) ++ polar k 2 ++ polar k (Bars.chord ω) ++
  (List.range I.m).map (fun i => Bars.R₀ * Bars.chord (I.rotations i))

theorem lengths_rat (q : ℚ) (hq : A.Admissible q) (k : ℕ) :
    ∀ x ∈ lengths (A.book q hq) k, Rational x := by
  intro x hx
  simp only [lengths,List.mem_append,List.mem_cons] at hx
  rcases hx with (((h|h)|h)|h)|h
  · rw [h];exact threshold_rat A q hq k
  · exact constants_rat _ h
  · exact polar_rat _ rat_two _ h
  · exact polar_rat _ (show Rational (Bars.chord ω) from ⟨8/5,by rw [omega_chord];norm_num⟩) _ h
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    exact encoded_length A q hq i

/-- At perpendicular dimension k≥1, the poles are indexed 0,...,k.
At k=0 no pole-pole lengths are required. -/
lemma polar_mem (I : Input) (k : ℕ) {i j : ℕ} (h : i < j) (hj : j ≤ k) :
    252 * Bars.segment ω (k-1) i j ∈ lengths I k := by
  have hn : k-1+1=k := by omega
  rw [Bars.all_segments _ _ h (by omega),hn]
  simp only [lengths,List.mem_append]
  split
  · exact .inl (.inl (.inr (List.mem_map.mpr ⟨k-j,List.mem_range.mpr (by omega),rfl⟩)))
  · exact .inl (.inr (List.mem_map.mpr ⟨k-j,List.mem_range.mpr (by omega),rfl⟩))

lemma boost_threshold (Q k : ℕ) (h : Integral (Q*x)) : Integral ((Q:ℝ)^(k+2)*x) := by
  rw [pow_succ,mul_assoc]
  exact (show Integral ((Q:ℝ)^(k+1)) from ⟨(Q:ℤ)^(k+1),by simp⟩).mul h

/-- k is the perpendicular dimension. For k=0 the polar condition is empty.
All constants needed for both planar and lifted models use the same Q. -/
structure Rescaled (I : Input) (k Q : ℕ) : Prop where
  scale : 0 < Q
  fixed : ∀ x ∈ constants, Integral (Q*x)
  poles : ∀ i j : ℕ, i < j → j ≤ k → Integral (Q*(252 * Bars.segment ω (k-1) i j))
  chain : ∀ i < I.m, Integral (Q*Bars.R₀ * Bars.chord (I.rotations i))
  bound : Integral ((Q:ℝ)^(k+2) * threshold I k)

theorem one_scale (q : ℚ) (hq : A.Admissible q) (k : ℕ) :
    ∃ Q : ℕ, Rescaled (A.book q hq) k Q := by
  obtain ⟨Q,hQ,h⟩ := clear_list _ (lengths_rat A q hq k)
  refine ⟨Q,hQ,?_,fun i j hi hj => h _ (polar_mem _ _ hi hj),?_,?_⟩
  · intro x hx
    apply h
    simp [lengths,hx]
  · intro i hi
    rw [mul_assoc]
    apply h
    simp only [lengths,List.mem_append]
    exact .inr (List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩)
  · apply boost_threshold
    apply h
    simp [lengths]

/-- Preserve all data apart from the order of the chain labels. -/
def reorder (o : ℕ → Codes.Label V C) (h : Codes.Ordered A.m o) : Code V C W :=
  { A with order := o, perm := h }

variable (o : ℕ → Codes.Label V C) (h : Codes.Ordered A.m o)

lemma reorder_admissible {q : ℝ} (hq : A.Admissible q) :
    (reorder A o h).Admissible q := by
  refine ⟨hq.left,hq.right,?_⟩
  have e : (reorder A o h).margin = A.margin := by
    simp only [Code.margin,Code.core,Code.aux,after_append,after_map]
    rfl
  rw [e]
  exact hq.fine

lemma reorder_gamma {q : ℝ} (hq : A.Admissible q) :
    ((reorder A o h).book q (reorder_admissible A o h hq)).γ = (A.book q hq).γ := by
  simp only [Input.γ,Code.book,Code.core,after_map]
  rfl

theorem reorder_rotation {q : ℝ} (hq : A.Admissible q) {i j : ℕ}
    (hij : o i = A.order j) :
    ((reorder A o h).book q (reorder_admissible A o h hq)).rotations i =
    (A.book q hq).rotations j := by
  simp only [Input.rotations,letter,Input.rows,Code.book,Code.core,Code.aux,List.map_append,
    List.map_map,Function.comp_def,valAt,Codes.col,Codes.outCol,reorder,hij]
  rfl

theorem reorder_rescaled {q : ℝ} {k Q : ℕ} (hq : A.Admissible q)
    (hs : Rescaled (A.book q hq) k Q) :
    Rescaled ((reorder A o h).book q (reorder_admissible A o h hq)) k Q := by
  refine ⟨hs.scale,hs.fixed,hs.poles,?_,?_⟩
  · intro i _
    obtain ⟨j,⟨hj,he⟩,_⟩ := A.perm (o i)
    rw [reorder_rotation A o h hq he.symm]
    exact hs.chain j hj
  · unfold threshold
    rw [reorder_gamma]
    exact hs.bound

theorem sin_pos (I : Input) {i : ℕ} (hi : i < I.m) : 0 < (I.rotations i).val.2 := by
  have hh : cost I.model i + ds (I.rotations i) J < 1 / 10000 :=
    lt_of_le_of_lt (cost_mono I.model (show i+1 ≤ I.m from hi)) I.small_cost
  have hn : 0 ≤ cost I.model i := cost_mono I.model (Nat.zero_le _)
  have he := square (I.rotations i).val J.val
  change ds (I.rotations i) J ^2 = ((I.rotations i).val.1-0)^2+((I.rotations i).val.2-1)^2 at he
  have hpos : 0 ≤ ds (I.rotations i) J := pos _ _
  have hd : ds (I.rotations i) J < 1 / 10000 := by linarith
  nlinarith only [he,hd,hpos,sq_nonneg ((I.rotations i).val.1-0),
    sq_nonneg ((I.rotations i).val.2)]

theorem positive_chord (I : Input) {i : ℕ} (hi : i < I.m) :
    0 < Bars.chord (I.rotations i) := by
  have h := sin_pos I hi
  have hr : 0 ≤ Bars.chord (I.rotations i) := pos _ _
  apply lt_of_le_of_ne hr
  intro he
  have hx := Bars.chord_sq (I.rotations i)
  rw [← he] at hx
  have ht := (I.rotations i).property
  rw [show (I.rotations i).val.1=1 by linarith] at ht
  nlinarith only [ht,h]

theorem positive_threshold (I : Input) (k : ℕ) : 0 < threshold I k := by
  apply mul_pos (Hull.concrete_factor_pos ω omega_signs.1 omega_signs.2 k)
  have hg := Input.radius_gap I
  unfold Hull.T2 Hull.a Hull.b Hull.c
  unfold Hull.b at hg
  linarith only [hg]

theorem constants_pos (x : ℝ) (hx : x ∈ constants) : 0 < x := by
  simp only [constants,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    norm_num [Bars.R₀,Bars.a,Bars.b,Bars.c,Bars.H]

theorem pole_positive (k : ℕ) {i j : ℕ} (h : i < j) (hj : j ≤ k) :
    0 < 252 * Bars.segment ω (k-1) i j := by
  rw [Bars.all_segments _ _ h (by omega),omega_chord]
  apply mul_pos (by norm_num)
  apply mul_pos (pow_pos (abs_pos.mpr omega_signs.2.ne') _)
  split <;> norm_num

def PositiveInteger (x : ℝ) := Integral x ∧ 0 < x
theorem Rescaled.positive {I : Input} {k Q : ℕ} (hh : Rescaled I k Q) :
    (∀ x ∈ constants, PositiveInteger (Q*x)) ∧
    (∀ i j : ℕ, i < j → j ≤ k → PositiveInteger (Q*(252 * Bars.segment ω (k-1) i j))) ∧
    (∀ i < I.m, PositiveInteger (Q*Bars.R₀ * Bars.chord (I.rotations i))) ∧
    PositiveInteger ((Q:ℝ)^(k+2) * threshold I k) := by
  have hQ : (0:ℝ) < Q := Nat.cast_pos.mpr hh.scale
  exact ⟨fun x hx => ⟨hh.fixed x hx,mul_pos hQ (constants_pos x hx)⟩,
    fun i j h hj => ⟨hh.poles i j h hj,mul_pos hQ (pole_positive _ h hj)⟩,
    fun i hi => ⟨hh.chain i hi,mul_pos (mul_pos hQ Bars.Rpos) (positive_chord I hi)⟩,
    hh.bound,mul_pos (pow_pos hQ _) (positive_threshold I k)⟩

/-- Volume homogeneity for arbitrary nonnegative real scaling. -/
theorem scale_factor (k : ℕ) {Q : ℝ} (hQ : 0 ≤ Q) :
    Hull.factor k (Hull.scaledPoles ω k (Q*252)) =
    Q^k * Hull.factor k (Hull.scaledPoles ω k 252) := by
  unfold Hull.factor Hull.poleVolume
  rw [Hull.scaled_det,Hull.scaled_det,mul_pow,mul_assoc,abs_mul,abs_of_nonneg (pow_nonneg hQ _)]
  ring

theorem scale_volume (k : ℕ) {Q : ℝ} (hQ : 0 ≤ Q) (S : ℝ) :
    Hull.factor k (Hull.scaledPoles ω k (Q*252)) * (Q^2*S) =
    Q^(k+2) * (Hull.factor k (Hull.scaledPoles ω k 252)*S) := by
  rw [scale_factor _ hQ,pow_add]; ring

theorem scaled_test (k : ℕ) {Q : ℝ} (hQ : 0 < Q) (I : Input) (S : ℝ) :
    Q^(k+2)*threshold I k < Hull.factor k (Hull.scaledPoles ω k (Q*252)) * (Q^2*S) ↔
    Hull.T2 I.γ < S := by
  rw [scale_volume k hQ.le,threshold,mul_lt_mul_iff_right₀ (pow_pos hQ _),
    mul_lt_mul_iff_right₀ (Hull.concrete_factor_pos ω omega_signs.1 omega_signs.2 k)]

/-- One offset q, one positive integer Q and one integer volume threshold
for all orders of the same chain labels. Neither q nor Q is claimed unique. -/
theorem common_scale (k : ℕ) :
    ∃ (q : ℚ) (hq : A.Admissible q) (Q : ℕ) (T : ℤ),
      0 < Q ∧ 0 < T ∧
      ∀ (o' : ℕ → Codes.Label V C) (h' : Codes.Ordered A.m o'),
        let I := (reorder A o' h').book q (reorder_admissible A o' h' hq)
        Rescaled I k Q ∧ (Q:ℝ)^(k+2)*threshold I k = T := by
  obtain ⟨q,hq⟩ := A.choose
  obtain ⟨Q,hQ⟩ := one_scale A q hq k
  obtain ⟨T,hT⟩ := hQ.bound
  have ht := hQ.positive.2.2.2.2
  rw [hT] at ht
  refine ⟨q,hq,Q,T,hQ.scale,Int.cast_pos.mp ht,?_⟩
  intro o' h'
  refine ⟨reorder_rescaled A o' h' hq hQ,?_⟩
  dsimp only [threshold]
  rw [reorder_gamma]
  exact hT

#print axioms encoded_lift
#print axioms encoded_length
#print axioms omega_value
#print axioms pole_coords
#print axioms pole_length
#print axioms threshold_rat
#print axioms one_scale
#print axioms reorder_rotation
#print axioms sin_pos
#print axioms Rescaled.positive
#print axioms scaled_test
#print axioms common_scale

end
end SignedWalk.Circle.Radix.IntegerBars
