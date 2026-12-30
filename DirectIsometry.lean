/-
Every distance-preserving self-map in this finite coordinate model is a
composition of translations and reflections. No linearity is presumed.
-/
import DirectQuotient

namespace SignedWalk.Circle.Direct
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
variable {k : ℕ}

theorem dichotomy (f : Space k → Space k)
    (h : ∀ x y, sd (f x) (f y) = sd x y) :
    Signed 1 f ∨ Signed (-1) f := by
  let a := (anchor 1 J : Option (Fin (k+1)) → Space k)
  obtain ⟨g,hg,ha⟩ := normalize_anchors 1 J (fun i => f (a i))
    (fun i j => h (a i) (a j))
  obtain ⟨u,hu,lu,_⟩ := hg.undo
  have hh (x y) : sd (g (f x)) (g (f y)) = sd x y := (hg.metric _ _).trans (h x y)
  rcases stabilize one_pos (show J.val.2 ≠ 0 by norm_num [J]) hh ha with hs|hs
  · have he : f=u := by
      funext x
      have hh' : g (f x)=x := congrFun hs x
      exact (lu (f x)).symm.trans (congrArg u hh')
    rw [he]
    exact .inl hu
  · have he : f=(fun x => u (reflect ex x)) := by
      funext x
      have hh' : g (f x)=reflect ex x := congrFun hs x
      exact (lu (f x)).symm.trans (congrArg u hh')
    rw [he]
    right
    simpa only [one_mul] using hu.comp (Signed.mirror ex ex_ne)

#print axioms dichotomy
end
end SignedWalk.Circle.Direct
