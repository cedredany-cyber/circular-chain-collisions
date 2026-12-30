import HullJoin

namespace SignedWalk.Circle.Hull
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
variable {P : Vec → Prop} {S : Plane → Prop}
variable {L R H u s : ℝ} {x : Plane} {y : Vec}

def triple (L R u H s : ℝ) (p : Plane) :=
  p=(-L,0) ∨ p=(R,0) ∨ p=(u,s*H)

theorem triple_hull (sg : s=1 ∨ s= -1) (w : 0 < L+R) (ht : 0 < H) (p : Plane) :
    hull (triple L R u H s) p ↔ Triangle L R u H s p := by
  have sq : s*(s*H)=H := by rcases sg with rfl|rfl <;> ring
  have wall : ∀ q, triple L R u H s q → tent L R u H s q := by
    rintro q (rfl|rfl|rfl)
    · simp [tent,ht.le,mul_nonneg ht.le (show 0 ≤ R+L by linarith)]
    · simp [tent,ht.le,mul_nonneg ht.le (show 0 ≤ R+L by linarith)]
    · exact apex sq
  constructor
  · intro hp
    refine ⟨?_,hull_tent wall hp⟩
    induction hp with
    | vertex h =>
      rcases h with rfl|rfl|rfl
      · simp
      · simp
      · dsimp;rw [sq];exact ht.le
    | @join a b t _ _ h h' j k =>
      dsimp [blend]
      linarith only [mul_nonneg (sub_nonneg.mpr h') j,mul_nonneg h k]
  · rintro ⟨a,b⟩
    exact triangle_inside w ht sg (.inl rfl) (.inr (.inl rfl)) (.inr (.inr rfl)) a b

def withOrigin (S : Plane → Prop) (p : Plane) := S p ∨ p=noPoint

theorem insert_origin (zero : vHull P noVec) :
    full P (withOrigin S) x y ↔ full P S x y := by
  constructor
  · intro h
    induction h with
    | plane h =>
      rcases h with hs|rfl
      · exact .plane hs
      · exact poleH zero
    | pole p => exact .pole p
    | join _ _ a b j k => exact .join j k a b
  · intro h
    induction h with
    | plane h => exact .plane (.inl h)
    | pole p => exact .pole p
    | join _ _ a b j k => exact .join j k a b

def simplexJoin (P : Vec → Prop) (p q : Plane) := full P (fun z => z=p ∨ z=q)

theorem sector_simplex (sg : s=1 ∨ s= -1) (w : 0 < L+R) (ht : 0 < H)
    (base : L=0 ∨ R=0) (zero : vHull P noVec) :
    Join P (Triangle L R u H s) x y ↔
    simplexJoin P (R-L,0) (u,s*H) x y := by
  have h : hull (triple L R u H s) = Triangle L R u H s :=
    funext fun p => propext (triple_hull sg w ht p)
  have e : triple L R u H s = withOrigin (fun z => z = (R-L,0) ∨ z = (u,s*H)) := by
    funext z
    rcases base with rfl|rfl <;> simp [triple,withOrigin,noPoint,or_comm,or_left_comm,or_assoc]
  rw [← h,e,← full_iff (.vertex (.inr rfl)) zero,insert_origin zero]
  rfl

#print axioms triple_hull
#print axioms insert_origin
#print axioms sector_simplex
end
end SignedWalk.Circle.Hull
