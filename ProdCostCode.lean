/-
Final extraction of the chord numerator and identification with the code.
The chronological trace includes all integer products, additions and
subtractions in forming the rotations from the supplied coefficient list.
-/
import ProdCostStage
namespace SignedWalk.Circle.Radix.Size.ProdCost
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {D T p : ℕ} {l : List ℤ} {s : Stage} {a : State}

structure Output where
  v : Triple
  num : ℤ
  trace : List Gate
deriving Repr, DecidableEq

def modY (t : Triple) := if t.y < 0 then (negGate t).out else t.y
def doubleY (t : Triple) : Gate := ⟨.add,modY t,modY t⟩

lemma modY_abs (t : Triple) : modY t = |t.y| := by
  by_cases h : t.y < 0
  · simp [modY,h,negGate,Gate.out,abs_of_neg h]
  · simp [modY,h,abs_of_nonneg (le_of_not_gt h)]

lemma doubleY_out (t : Triple) : (doubleY t).out = 2*|t.y| := by
  simp [doubleY,Gate.out,modY_abs,two_mul]

def finish (s : Stage) : Output :=
  let v := s.calcRev.v
  let g := doubleY v
  ⟨v,g.out,s.ups ++ s.calcRev.rev.reverse ++ [negGate v,g]⟩

def column (D T p : ℕ) (l : List ℤ) := finish (compute T p D l)

theorem column_length (D T p : ℕ) (l : List ℤ) :
    (column D T p l).trace.length = 71*l.length+8 := by
  obtain ⟨hu,hr⟩ := lengths D T p l
  simp only [column,finish,List.length_append,List.length_reverse,List.length_cons,
    List.length_nil,hu,hr]
  omega

lemma Stage.Valid.finish_safe (h : s.Valid a D) : Safe (finish s).trace (2*D) := by
  obtain ⟨hu,z,hz,_⟩ := h
  have ht := hz.1.limits.2.1
  have hr : Safe s.calcRev.rev.reverse D := fun g hg => hz.2 g (by simpa using hg)
  have he : D ≤ 2*D := by omega
  have hv : |modY s.calcRev.v| ≤ ((2*D:ℕ):ℤ) := by
    rw [modY_abs,abs_abs]
    exact ht.trans (by exact_mod_cast he)
  have hs : (doubleY s.calcRev.v).fits (2*D) := by
    refine ⟨hv,hv,?_⟩
    rw [doubleY_out,abs_of_nonneg (by positivity)]
    push_cast
    exact mul_le_mul_of_nonneg_left ht (by decide)
  have hneg := (Safe.cons hz.1.neg (safe_nil _)).inc he
  exact ((hu.join hr).inc he).join (hneg.join (Safe.cons hs (safe_nil _)))

lemma Stage.Valid.chord (h : s.Valid a D) :
    (D:ℝ) * Bars.chord a = ((finish s).num : ℝ) := by
  obtain ⟨_,z,hz,rfl⟩ := h
  change (D:ℝ) * Bars.chord (act z z) = ((doubleY s.calcRev.v).out:ℝ)
  rw [Bars.half_chord,doubleY_out]
  push_cast
  rw [← hz.1.2.2.2,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) D)]
  ring

variable {V C W : Type} (A : Code V C W)

/-- The coefficient table is an input to the arithmetic circuit. -/
noncomputable def run (p i : ℕ) :=
  column (1000000*(A.m+1)) (Dstar A) p ((A.core++A.aux).map (valAt i))

theorem run_length (p i : ℕ) :
    (run A p i).trace.length = 71 * Jn A + 8 := by
  rw [run,column_length,List.length_map,Jn]

theorem run_stage (p : ℕ) (hq : A.Admissible ((p:ℝ)/(Dstar A:ℝ)))
    (i : ℕ) (hi : i < A.m) :
    (compute (Dstar A) p (1000000*(A.m+1)) ((A.core++A.aux).map (valAt i))).Valid
      ((A.book _ hq).rotations i) (E A p) := by
  have h := stage_valid (p:=p) (D:=1000000*(A.m+1)) (star_positive A hq)
    (by omega) (column_eight (A.book _ hq) i hi)
  rw [List.length_map] at h
  change Stage.Valid _ (step A.s ((A.book _ hq).rows.map (valAt i))
    (J*offset ((p:ℝ)/Dstar A))) _
  rw [IntegerBars.initial,show A.s = 1/((1000000*(A.m+1):ℕ):ℝ) from by simp [Code.s]]
  exact h

theorem column_result (p : ℕ) (hq : A.Admissible ((p:ℝ)/(Dstar A:ℝ)))
    (i : ℕ) (hi : i < A.m) :
    ∃ z : State, (run A p i).v.Rep z (E A p) ∧ (A.book _ hq).rotations i = z*z := by
  obtain ⟨_,z,h,he⟩ := run_stage A p hq i hi
  exact ⟨z,h.1,he⟩

theorem column_cost (p : ℕ) (hq : A.Admissible ((p:ℝ)/(Dstar A:ℝ)))
    (i : ℕ) (hi : i < A.m) :
    (run A p i).trace.length = 71*Jn A + 8 ∧
    Safe (run A p i).trace (2*E A p) ∧
    (run A p i).v.d = (E A p:ℤ) ∧
    (E A p:ℝ)* Bars.chord ((A.book _ hq).rotations i) = ((run A p i).num:ℝ) := by
  have h := run_stage A p hq i hi
  obtain ⟨_,hz,_⟩ := column_result A p hq i hi
  exact ⟨run_length A p i,h.finish_safe,hz.2.1,h.chord⟩

#print axioms column_length
#print axioms run_length
#print axioms column_result
#print axioms column_cost
end SignedWalk.Circle.Radix.Size.ProdCost

