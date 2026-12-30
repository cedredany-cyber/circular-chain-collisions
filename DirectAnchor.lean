/-
Rigidity of the labelled pole gauge under direct isometries.
-/
import DirectOrientation

namespace SignedWalk.Circle.Direct
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
variable {k : ℕ}

lemma dot_project (x : Fin k → ℝ) (y : Bars.Vec) (r : ℝ)
    (n : ℕ) (hn : n ≤ k) :
    Bars.dot n (extend x) (extend (fun j : Fin k => r*y j.val)) =
    r * Bars.dot n (extend x) y := by
  induction n with
  | zero => simp [Bars.dot]
  | succ n ih =>
    rw [Bars.dot,ih (by omega),Bars.dot]
    simp only [extend,dite_eq_left (show n < k by omega)]
    ring

lemma pole_ip (x : Space k) (Q : ℝ) (w : State) (i : Fin (k+1)) :
    ip x (anchor Q w (some i)) =
    Q*Bars.H * Bars.dot k (extend x.2) (Bars.simplex w k i.val) := by
  simp only [ip,anchor,Bars.O,mul_zero,zero_add]
  exact dot_project _ _ _ _ le_rfl

lemma first_ip (x : Space k) (Q : ℝ) (w : State) :
    ip x (anchor Q w none) = x.1.2*(Q*Bars.R₀) := by
  simp [ip,anchor,Bars.embed,Bars.scale,J]

lemma span_aux (w : State) (hw : w.val.2 ≠ 0) (x : Fin k → ℝ)
    (h : ∀ i : Fin (k+1), Bars.dot k (extend x) (Bars.simplex w k i.val) =
      Bars.dot k (extend x) (Bars.simplex w k 0)) :
    x = 0 := by
  cases k with
  | zero => funext i; exact Fin.elim0 i
  | succ k =>
    have hv := Bars.simplex_spans w hw k (extend x) (fun i hi => h ⟨i,by omega⟩)
    funext j
    simpa [extend,j.isLt] using hv j.val j.isLt

variable {Q : ℝ} {w : State}
theorem resolve_last (hQ : 0 < Q) (hw : w.val.2 ≠ 0) (x : Space k) (c : ℝ)
    (h : ∀ i, ip x (anchor Q w i) = c) : x.2 = 0 ∧ c=0 ∧ x.1.2=0 := by
  have hh (i : Fin (k+1)) := (pole_ip x Q w i).symm.trans (h (some i))
  have hz : x.2 = 0 := by
    apply span_aux w hw
    intro i
    exact mul_left_cancel₀ (mul_pos hQ Bars.Hpos).ne' ((hh i).trans (hh 0).symm)
  have hc : c=0 := by
    rw [← hh 0,hz,Bars.dot_zero _ _ (fun j _ => extend_zero j),mul_zero]
  have hr := h none
  rw [first_ip,hc] at hr
  exact ⟨hz,hc,(mul_eq_zero.mp hr).resolve_right (mul_pos hQ Bars.Rpos).ne'⟩

theorem alternatives (hQ : 0 < Q) (hw : w.val.2 ≠ 0) (p q : Space k)
    (h : ∀ i, sd p (anchor Q w i) = sd q (anchor Q w i)) :
    p=q ∨ p=reflect ex q := by
  have hs : ∀ i, ip (p-q) (anchor Q w i) = (ip p p-ip q q)/2 := by
    intro i
    rw [subL]
    have he := h i
    rw [sd_eq,sd_eq] at he
    linarith
  obtain ⟨hl,hn,hy⟩ := resolve_last hQ hw _ _ hs
  have hl' : p.2 = q.2 := sub_eq_zero.mp hl
  have hy' : p.1.2 = q.1.2 := sub_eq_zero.mp hy
  unfold ip at hn
  rw [hl',hy'] at hn
  have hmul : (p.1.1-q.1.1)*(p.1.1+q.1.1) = 0 := by linarith only [hn]
  rcases mul_eq_zero.mp hmul with hx|hx
  · exact .inl (Prod.ext (Prod.ext (sub_eq_zero.mp hx) hy') hl')
  · right
    rw [lin_ex]
    exact Prod.ext (Prod.ext (eq_neg_of_add_eq_zero_left hx) hy') hl'

lemma ex_ne : (ex : Space k) ≠ 0 := by
  intro h
  exact one_ne_zero (congrArg (fun z : Space k => z.1.1) h : (1:ℝ)=0)

lemma flip_anchor (Q : ℝ) (w : State) (i : Option (Fin (k+1))) :
    reflect ex (anchor Q w i) = anchor Q w i := by
  rw [lin_ex]
  cases i <;> simp [anchor,Bars.O,Bars.embed,Bars.scale,J]

lemma sep_ex (p : Space k) (h : sd (reflect ex p) ex = sd p ex) :
    reflect ex p = p := by
  rw [sd_eq,sd_eq,reflect_ip ex_ne,ip_ex,ip_ex,lin_ex,ip_ex] at h
  have hx : -p.1.1=p.1.1 := by dsimp at h; linarith
  rw [lin_ex,hx]

lemma fixes_ex (hQ : 0 < Q) (hw : w.val.2 ≠ 0) {f : Space k → Space k}
    (hm : ∀ x y, sd (f x) (f y) = sd x y)
    (ha : ∀ i, f (anchor Q w i) = anchor Q w i) (hx : f ex=ex) :
    f = fun x => x := by
  funext x
  have hh i : sd (f x) (anchor Q w i) = sd x (anchor Q w i) := by
    simpa only [ha] using hm x (anchor Q w i)
  rcases alternatives hQ hw _ _ hh with h|h
  · exact h
  · exact h.trans (sep_ex x (by rw [← h,← hx,hm,hx]))

theorem stabilize (hQ : 0 < Q) (hw : w.val.2 ≠ 0) {f : Space k → Space k}
    (hm : ∀ x y, sd (f x) (f y) = sd x y)
    (ha : ∀ i, f (anchor Q w i) = anchor Q w i) :
    f = (fun x => x) ∨ f = reflect ex := by
  have hh i : sd (f ex) (anchor Q w i) = sd ex (anchor Q w i) := by
    simpa only [ha] using hm ex (anchor Q w i)
  rcases alternatives hQ hw _ _ hh with h|h
  · exact .inl (fixes_ex hQ hw hm ha h)
  · let g := fun x => reflect ex (f x)
    have hgm (x y) : sd (g x) (g y) = sd x y :=
      ((Signed.mirror ex ex_ne).metric _ _).trans (hm x y)
    have hga i : g (anchor Q w i) = anchor Q w i := by
      unfold g;rw [ha,flip_anchor]
    have hgx : g ex = ex := by unfold g;rw [h,reflect_cancel ex_ne]
    have hg := fixes_ex hQ hw hgm hga hgx
    right
    funext x
    have hx : reflect ex (f x) = x := congrFun hg x
    exact (reflect_cancel ex_ne (f x)).symm.trans (congrArg (reflect ex) hx)

theorem direct_stabilizer (hQ : 0 < Q) (hw : w.val.2 ≠ 0) {f : Space k → Space k}
    (hf : proper f) (ha : ∀ i, f (anchor Q w i) = anchor Q w i) :
    f = fun x => x := by
  rcases stabilize hQ hw hf.1 ha with h|h
  · exact h
  · subst f
    have he := proper.det hf (Signed.mirror ex ex_ne)
    norm_num at he

theorem normalize_anchors (Q : ℝ) (w : State)
    (x : Option (Fin (k+1)) → Space k)
    (h : ∀ i j, sd (x i) (x j) = sd (anchor Q w i) (anchor Q w j)) :
    ∃ f, Signed 1 f ∧ ∀ i, f (x i) = anchor Q w i := by
  let l := none :: (List.finRange (k+1)).map some
  have mem : ∀ i : Option (Fin (k+1)), i ∈ l := by
    intro i;cases i <;> simp [l,List.mem_finRange]
  obtain ⟨s,f,hs,hf⟩ := align x (anchor Q w) h l
  rcases hs.sign with he|he
  · subst s; exact ⟨f,hs,fun i => hf i (mem i)⟩
  · subst s
    have hh := (Signed.mirror ex ex_ne).comp hs
    rw [neg_one_mul,neg_neg] at hh
    exact ⟨_,hh,fun i => by rw [hf i (mem i),flip_anchor]⟩

theorem unique_normalization (hQ : 0 < Q) (hw : w.val.2 ≠ 0)
    (x : Option (Fin (k+1)) → Space k)
    (h : ∀ i j, sd (x i) (x j) = sd (anchor Q w i) (anchor Q w j)) :
    ∃! f, proper f ∧ ∀ i, f (x i) = anchor Q w i := by
  obtain ⟨f,hf,ha⟩ := normalize_anchors Q w x h
  refine ⟨f,⟨hf.proper,ha⟩,?_⟩
  rintro g ⟨hg,hb⟩
  obtain ⟨u,hu,lu,_⟩ := hf.undo
  have he := direct_stabilizer hQ hw (hg.comp hu.proper)
    (fun i => by simp only [← ha i,lu,hb i])
  funext y
  have ey : g (u (f y)) = f y := congrFun he (f y)
  rwa [lu] at ey

theorem proper_iff (f : Space k → Space k) : proper f ↔ Signed 1 f := by
  refine ⟨fun hf => ?_,Signed.proper⟩
  let a := (anchor 1 J : Option (Fin (k+1)) → Space k)
  obtain ⟨g,hg,ha⟩ := normalize_anchors 1 J (fun i => f (a i))
    (fun i j => hf.1 (a i) (a j))
  have he := direct_stabilizer one_pos (show J.val.2 ≠ 0 by norm_num [J]) (hg.proper.comp hf) ha
  obtain ⟨u,hu,lu,_⟩ := hg.undo
  have h : u=f := by
    funext x
    have hh : g (f x)=x := congrFun he x
    exact (congrArg u hh).symm.trans (lu (f x))
  exact h ▸ hu

#print axioms direct_stabilizer
#print axioms unique_normalization
#print axioms proper_iff
end
end SignedWalk.Circle.Direct
