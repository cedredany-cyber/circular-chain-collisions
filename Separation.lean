import Rotations
namespace SignedWalk.Circle.Radix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

def step : ℝ → List ℤ → State → State
  | _, [], a => a
  | s, n::l, a => (turn s)^n * step (s/128) l a

def after {α : Type} : ℝ → List α → ℝ
  | s, [] => s
  | s, _::l => after (s/128) l

theorem next_bound {α : Type} (l : List α) (s : ℝ) (hs : 0 < s) :
    0 < after s l ∧ after s l ≤ s := by
  induction l generalizing s with
  | nil => exact ⟨hs,le_rfl⟩
  | cons n l ih =>
    rw [after]
    have x := ih (s/128) (by linarith)
    exact ⟨x.1,by linarith [x.2]⟩

lemma tail (l : List ℤ) (s : ℝ) (a : State) (hs : 0 < s) (h1 : s ≤ 1) (k : ℝ)
    (hk : 0 ≤ k) (hm : ∀ n ∈ l, (n.natAbs:ℝ) ≤ k)
    (ha : δ a ≤ (4*k*128/127) * after s l) :
    δ (step s l a) ≤ (4*k*128/127) * s := by
  induction l generalizing s with
  | nil => exact ha
  | cons n l ih =>
    rw [step]
    apply (sub _ _).trans
    have hu := (int_bound (turn s) n).trans
      (mul_le_mul (hm n (by simp)) (turnBounds s hs h1).2 (nonneg _) hk)
    have hv := ih (s/128) (by linarith) (by linarith)
      (fun r hr => hm r (by simp [hr])) ha
    linarith

lemma strong (l : List ℤ) (s : ℝ) (a : State) (hs : 0 < s) (h1 : s ≤ 1/100)
    (hm : ∀ n ∈ l, (n.natAbs:ℝ) ≤ 8) (ha : δ a ≤ 32 * after s l)
    (bad : ¬∀ n ∈ l, n = 0) : 128 * after s l < δ (step s l a) := by
  induction l generalizing s with
  | nil => simp at bad
  | cons n l ih =>
    have hv : ∀ r ∈ l, (r.natAbs:ℝ) ≤ 8 := fun r hr => hm r (by simp [hr])
    rw [step,after]
    by_cases hz : n = 0
    · simp only [hz,zpow_zero,one_mul]
      exact ih (s/128) (by linarith) (by linarith) hv ha (by simpa [hz] using bad)
    · have hq := next_bound l (s/128) (by linarith)
      have hd := turnBounds s hs (by linarith)
      have hn := mul_le_mul (hm n (by simp)) hd.2 (nonneg _) (by norm_num)
      have hl := lower (turn s) n hz (by linarith)
      rw [after] at ha
      have ht := tail l (s/128) a (by linarith) (by linarith) 8 (by norm_num) hv
        (by linarith [hq.1])
      linarith [rev (turn s ^ n) (step (s/128) l a),hq.2,hd.1]

lemma clear (l : List ℤ) (s : ℝ) (a : State) (ok : ∀ n ∈ l, n = 0) :
    step s l a = a := by
  induction l generalizing s with
  | nil => rfl
  | cons n l ih =>
    rw [step,ok n (by simp),zpow_zero,one_mul]
    exact ih _ (fun r hr => ok r (by simp [hr]))

theorem vanish (l : List ℤ) (s : ℝ) (a : State) (hs : 0 < s) (h1 : s ≤ 1/100)
    (hm : ∀ n ∈ l, (n.natAbs:ℝ) ≤ 8) (ha : δ a ≤ 32 * after s l) :
    step s l a = 1 ↔ (∀ n ∈ l, n = 0) ∧ a = 1 := by
  by_cases ok : ∀ n ∈ l, n = 0
  · rw [clear _ _ _ ok]; exact ⟨fun h => ⟨ok,h⟩,fun h => h.2⟩
  · have x := strong l s a hs h1 hm ha ok
    have h : step s l a ≠ 1 := by
      intro e
      rw [e,δone] at x
      linarith [(next_bound l s hs).1]
    simp [h,ok]

theorem height (l v : List ℤ) (s : ℝ) (a : State) (hs : 0 < s) (h1 : s ≤ 1/100)
    (hm : ∀ n ∈ l, (n.natAbs:ℝ) ≤ 8) (hv : ∀ n ∈ v, (n.natAbs:ℝ) ≤ 2)
    (ha : δ a ≤ after (after s l) v / 100) :
    1 - (128 * after s l)^2/8 < (step s l (step (after s l) v a)).val.1 ↔
      ∀ n ∈ l, n = 0 := by
  have x := next_bound l s hs
  have hv' := next_bound v (after s l) x.1
  have h := tail v (after s l) a x.1 (by linarith [x.2]) 2 (by norm_num) hv
    (by linarith [hv'.1])
  let y := step (after s l) v a
  change δ y ≤ _ at h
  constructor
  · intro test
    by_contra hb
    have z := strong l s y hs h1 hm (by linarith [x.1]) hb
    change 1 - _ < (step s l y).val.1 at test
    nlinarith only [test,sq (step s l y),z,x.1]
  · intro ok
    rw [clear _ _ _ ok]
    change 1 - _ < y.val.1
    have b : δ y < 64*after s l := by linarith [x.1]
    nlinarith only [sq y,nonneg y,b,x.1]

lemma append (l v : List ℤ) (s : ℝ) (a : State) :
    step s (l++v) a = step s l (step (after s l) v a) := by
  induction l generalizing s with
  | nil => rfl
  | cons n l ih => simp only [List.cons_append,step,after,ih]

lemma after_append {α : Type} (l v : List α) (s : ℝ) :
    after s (l++v) = after (after s l) v := by
  induction l generalizing s with
  | nil => rfl
  | cons n l ih => simp only [List.cons_append,after,ih]
lemma after_map {α β : Type} (l : List α) (f : α → β) (s : ℝ) :
    after s (l.map f) = after s l := by
  induction l generalizing s with
  | nil => rfl
  | cons n l ih => simp only [List.map_cons,after,ih]

#print axioms strong
#print axioms vanish
#print axioms height

end
end SignedWalk.Circle.Radix
