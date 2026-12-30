/-
Extend arbitrary velocities on a nondegenerate ordered simplex to an
infinitesimal Euclidean motion. The accumulated field is a translation
plus a sum of explicit rank-two skew terms.
-/
import DirectAnchor
import BarsRigidity

namespace SignedWalk.Circle.Direct.Flex
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
variable {k : ℕ}

def first (p q u v : Space k) : Prop := ip (p-q) (u-v) = 0

def Euclidean (F : Space k → Space k) : Prop :=
  ∀ x y, first x y (F x) (F y)

lemma first.sub {p q u v a b : Space k} (h : first p q u v) (g : first p q a b) :
    first p q (u-a) (v-b) := by
  unfold first at *
  rw [show (u-a)-(v-b)=(u-v)-(a-b) by abel,subR,h,g,sub_self]

lemma Euclidean.add {F G : Space k → Space k} (h : Euclidean F) (g : Euclidean G) :
    Euclidean (fun x => F x + G x) := by
  intro x y
  unfold first
  rw [show F x + G x - (F y + G y) = (F x-F y)+(G x-G y) by abel,
      addR,h x y,g x y,add_zero]

def skew (o d w : Space k) (t : ℝ) (x : Space k) :=
  (ip (x-o) d / t) • w - (ip (x-o) w / t) • d

lemma skew_field (o d w : Space k) (t : ℝ) : Euclidean (skew o d w t) := by
  intro x y
  simp only [first,skew,subR,smulR,subL,div_eq_mul_inv]
  ring

def Separable (p : ℕ → Space k) (n : ℕ) : Prop :=
  ∀ i < n, ∃ d : Space k,
    ip (p (i+1)-p 0) d ≠ 0 ∧ ∀ j ≤ i, ip (p j-p 0) d = 0

theorem interpolate (p v : ℕ → Space k) (n : ℕ) (sep : Separable p n)
    (pair : ∀ i ≤ n, ∀ j ≤ n, first (p i) (p j) (v i) (v j)) :
    ∃ F, Euclidean F ∧ ∀ i ≤ n, F (p i) = v i := by
  induction n with
  | zero =>
    refine ⟨fun _ => v 0,fun _ _ => by simp [first],?_⟩
    intro i hi
    rw [show i=0 by omega]
  | succ n ih =>
    obtain ⟨F,hF,hv⟩ := ih (fun i hi => sep i (by omega))
      (fun i hi j hj => pair i (by omega) j (by omega))
    obtain ⟨d,hd,hz⟩ := sep n (Nat.lt_succ_self _)
    let w := v (n+1) - F (p (n+1))
    have hw (j : ℕ) (hj : j ≤ n) : ip (p (n+1)-p j) w = 0 := by
      have h := (pair _ le_rfl j (by omega)).sub (hF _ _)
      rw [hv j hj] at h
      simpa only [first,sub_self,sub_zero] using h
    let t := ip (p (n+1)-p 0) d
    refine ⟨_,hF.add (skew_field (p 0) d w t),?_⟩
    intro i hi
    by_cases he : i=n+1
    · subst i
      unfold skew t
      rw [div_self hd,one_smul,hw _ (Nat.zero_le _),zero_div,zero_smul,sub_zero]
      unfold w; abel
    · have h : i ≤ n := by omega
      have hh := hw i h
      have hh' := hw 0 (Nat.zero_le _)
      rw [subL] at hh hh'
      have hi' : ip (p i-p 0) w = 0 := by rw [subL]; linarith
      unfold skew
      rw [hz i h,hi',zero_div,zero_smul,zero_smul,sub_zero,add_zero,hv i h]

def axis (j : Fin k) : Space k := (Bars.O,fun i => if i=j then 1 else 0)

lemma dot_axis (x : Fin k → ℝ) (j : Fin k) (n : ℕ) (hn : n ≤ k) :
    Bars.dot n (extend x) (extend (axis j).2) = if j.val<n then x j else 0 := by
  induction n with
  | zero => simp [Bars.dot]
  | succ n ih =>
    rw [Bars.dot,ih (by omega)]
    by_cases h : j.val=n
    · subst n
      simp [axis,extend]
    · have he : (⟨n,by omega⟩ : Fin k) ≠ j := by
        intro e
        exact h (congrArg Fin.val e.symm)
      simp [axis,extend,show n<k by omega,he,show (j.val<n+1) ↔ j.val<n by omega]

lemma ip_axis (x : Space k) (j : Fin k) : ip x (axis j) = x.2 j := by
  rw [ip,dot_axis _ _ _ le_rfl]
  simp [axis,Bars.O,j.isLt]

theorem simplex_diff (w : State) (hw : w.val.2 ≠ 0) (k j : ℕ) (hj : j<k) :
    Bars.simplex w k (j+1) j ≠ Bars.simplex w k 0 j ∧
    ∀ i ≤ j, Bars.simplex w k i j = Bars.simplex w k 0 j := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      rw [show j=0 by omega]
      norm_num [Bars.simplex]
    | succ k =>
      have hn : w.val.1 ≠ 1 := by
        intro e
        have h := w.property
        rw [e] at h
        exact hw (by nlinarith)
      by_cases hl : j=k+1
      · subst j
        constructor
        · rw [Bars.simplex,Bars.simplex]
          simp [Bars.apex,Bars.base,Ne.symm hn]
        · intro i hi
          rw [Bars.simplex,Bars.simplex]
          simp [Bars.base,show i ≠ k+2 by omega]
      · obtain ⟨a,b⟩ := ih (by omega)
        constructor
        · rw [Bars.simplex,Bars.simplex]
          simp [Bars.base,hl,a,hw]
        · intro i hi
          rw [Bars.simplex,Bars.simplex]
          simp [Bars.base,hl,show i ≠ k+2 by omega,b i hi]

def atRef (k i : ℕ) : Option (Fin (k+1)) :=
  if h : i ≤ k then some ⟨i,by omega⟩ else none

theorem anchor_sep {Q : ℝ} (hQ : 0 < Q) (w : State) (hw : w.val.2 ≠ 0) (k : ℕ) :
    Separable (fun i => anchor Q w (atRef k i)) (k+1) := by
  intro i hi
  by_cases h : i=k
  · subst i
    refine ⟨ey,?_,?_⟩
    · rw [subL,ip_ey,ip_ey]
      simpa [atRef,anchor,Bars.O,Bars.embed,Bars.scale,J] using (mul_pos hQ Bars.Rpos).ne'
    · intro j hj
      rw [subL,ip_ey,ip_ey]
      simp [atRef,hj,anchor,Bars.O]
  · have hi' : i<k := by omega
    let a : Fin k := ⟨i,hi'⟩
    obtain ⟨hd,hz⟩ := simplex_diff w hw k i hi'
    refine ⟨axis a,?_,?_⟩
    · rw [subL,ip_axis,ip_axis,sub_ne_zero]
      have hp := (mul_pos hQ Bars.Hpos).ne'
      simp only [atRef,dite_eq_left (show i+1≤k from hi'),dite_eq_left (Nat.zero_le k),anchor]
      exact fun he => hd (mul_left_cancel₀ hp he)
    · intro j hj
      rw [subL,ip_axis,ip_axis,sub_eq_zero]
      simp [atRef,anchor,a,show j ≤ k by omega,hz j hj]

theorem anchor_field {Q : ℝ} (hQ : 0 < Q) (w : State) (hw : w.val.2 ≠ 0)
    (v : Option (Fin (k+1)) → Space k)
    (pair : ∀ i j, first (anchor Q w i) (anchor Q w j) (v i) (v j)) :
    ∃ F, Euclidean F ∧ ∀ i, F (anchor Q w i) = v i := by
  obtain ⟨F,hF,h⟩ := interpolate _ (fun i => v (atRef k i)) _ (anchor_sep hQ w hw k)
    (fun _ _ _ _ => pair _ _)
  refine ⟨F,hF,?_⟩
  rintro (_|i)
  · simpa [atRef] using h (k+1) le_rfl
  · simpa [atRef,show i.val ≤ k by omega] using h i.val i.isLt.le

#print axioms interpolate
#print axioms simplex_diff
#print axioms anchor_field
end
end SignedWalk.Circle.Direct.Flex
