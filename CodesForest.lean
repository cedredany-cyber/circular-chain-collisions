/-
A finite linear forest is represented as a subgraph of a path on the vertex set.
The order contains all vertices, including isolated ones. The rank values need not
be dense as long as 'consecutive' means no vertex lies strictly in between.
-/
import CodesReturn
import Mathlib.Data.Fintype.EquivFin

namespace Codes.Graph
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable {U : Type} {n : ℕ} {I : Inc U n} {S : E n → Prop} {r : U → ℕ}

def PathOrder (I : Inc U n) (S : E n → Prop) (r : U → ℕ) :=
  ∀ e, S e → ∀ u v, I u e = true → I v e = true → ∀ z, r u < r z → r z < r v → False

def LinearForest (I : Inc U n) (S : E n → Prop) :=
  ∃ r : U → ℕ, Function.Injective r ∧ PathOrder I S r

def Consecutive {A : Type} (p : A → ℕ) (d : A → Bool) :=
  ∀ x y, d x = true → d y = true → ∀ z, p x < p z → p z < p y → d z = true

lemma between_ends (g : Simple I) (e : E n) {u v z : U}
    (huv : u ≠ v) (hu : I u e = true) (hv : I v e = true)
    (hz : I z e = true) : z = u ∨ z = v := by
  obtain ⟨a,b,_,he⟩ := g.ends e
  rw [he] at hu hv hz
  rcases hu with rfl|rfl <;> rcases hv with rfl|rfl <;> simp_all; exact hz.symm

theorem necessary (g : Simple I) (p : Col U n → ℕ) (hp : Function.Injective p) :
    LinearForest I (fun e => Consecutive p (D I e)) := by
  refine ⟨fun u => p (marker u),?_,?_⟩
  · intro u v h
    have := hp h
    simpa [marker,T] using this
  · intro e he u v hu hv z hl hr
    change p (marker u) < p (marker z) at hl
    change p (marker z) < p (marker v) at hr
    have hz := (marker_iff I e z).mp
      (he _ _ ((marker_iff I e u).mpr hu) ((marker_iff I e v).mpr hv) _ hl hr)
    have hne : u ≠ v := by rintro rfl;omega
    rcases between_ends g e hne hu hv hz with h|h <;> subst z <;> omega

/-- Two selected edges with a common upper endpoint must be the same.
    The second orientation is proved simultaneously by indexing the order relation. -/
lemma unique_left (g : Simple I) (hr : Function.Injective r) (ho : PathOrder I S r)
    {e f : E n} {x y z : U} (he : S e) (hf : S f)
    (hx : I x e = true) (hy : I y e = true) (hz : I z f = true) (hy' : I y f = true)
    (hxy : r x < r y) (hzy : r z < r y) : e = f := by
  have hn : x ≠ y := by rintro rfl;omega
  have h1 := ho e he x y hx hy z
  have h2 := ho f hf z y hz hy' x
  have : x = z := hr (le_antisymm (le_of_not_gt (fun h => h2 h hxy)) (le_of_not_gt (fun h => h1 h hzy)))
  subst z
  exact g.unique e f x y hn hx hy hz hy'

lemma unique_right (g : Simple I) (hr : Function.Injective r) (ho : PathOrder I S r)
    {e f : E n} {x y z : U} (he : S e) (hf : S f)
    (hx : I x e = true) (hy : I y e = true) (hx' : I x f = true) (hz : I z f = true)
    (hxy : r x < r y) (hxz : r x < r z) : e = f := by
  have hn : x ≠ y := by rintro rfl;omega
  have h1 := ho e he x y hx hy z
  have h2 := ho f hf x z hx' hz y
  have : y = z := hr (le_antisymm (le_of_not_gt (fun h => h1 hxz h)) (le_of_not_gt (fun h => h2 hxy h)))
  subst z
  exact g.unique e f x y hn hx hy hx' hz

def active (I : Inc U n) (S : E n → Prop) (c : Col U n) := ∃ e, S e ∧ D I e c = true
def Left (I : Inc U n) (S : E n → Prop) (r : U → ℕ) (c : Col U n) (z : U) :=
  ∃ f t, S f ∧ D I f c = true ∧ I t f = true ∧ I z f = true ∧ r t < r z
def Right (I : Inc U n) (S : E n → Prop) (r : U → ℕ) (c : Col U n) (z : U) :=
  ∃ f t, S f ∧ D I f c = true ∧ I t f = true ∧ I z f = true ∧ r z < r t
def slot (I : Inc U n) (S : E n → Prop) (r : U → ℕ) (c : Col U n) (z : U) : ℕ := by
  classical
  exact if Left I S r c z then
    (if Right I S r c z then 4*r z + 4 else 4*r z + 3) else 4*r z + 5

def KeySpec (I : Inc U n) (S : E n → Prop) (r : U → ℕ) (c : Col U n) (k : ℕ) :=
  ∀ e, S e → ∀ x y, I x e = true → I y e = true → r x < r y →
    (D I e c = true ↔ 4*r x+4 ≤ k ∧ k ≤ 4*r y+4)

lemma active_slot (g : Simple I) (hr : Function.Injective r) (ho : PathOrder I S r)
    (c : Col U n) (z : U) (hz : ∀ i, D I i c = true → I z i = true) (ha : active I S c) :
    KeySpec I S r c (slot I S r c z) := by
  classical
  have side : Left I S r c z ∨ Right I S r c z := by
    obtain ⟨e,he,hc⟩ := ha
    obtain ⟨u,v,huv,ends⟩ := g.ends e
    have hu := (ends u).mpr (.inl rfl)
    have hv := (ends v).mpr (.inr rfl)
    have neq : r u ≠ r v := fun h => huv (hr h)
    rcases (ends z).mp (hz e hc) with h|h <;> subst z
    · by_cases h : r v < r u
      · exact .inl ⟨e,v,he,hc,hv,hu,h⟩
      · exact .inr ⟨e,v,he,hc,hv,hu,by omega⟩
    · by_cases h : r u < r v
      · exact .inl ⟨e,u,he,hc,hu,hv,h⟩
      · exact .inr ⟨e,u,he,hc,hu,hv,by omega⟩
  intro e he x y hx hy hxy
  have hne : x ≠ y := by rintro rfl;omega
  constructor
  · intro hc
    rcases between_ends g e hne hx hy (hz _ hc) with h|h <;> subst z
    · have hR : Right I S r c x := ⟨e,y,he,hc,hy,hx,hxy⟩
      unfold slot;split_ifs <;> omega
    · have hL : Left I S r c y := ⟨e,x,he,hc,hx,hy,hxy⟩
      unfold slot;split_ifs <;> omega
  · intro h
    have hl := ho e he x y hx hy z
    have b : 4*r z+3 ≤ slot I S r c z ∧ slot I S r c z ≤ 4*r z+5 := by
      unfold slot; split_ifs <;> omega
    have which : z = x ∨ z = y := by
      by_cases hzx : r z = r x
      · exact .inl (hr hzx)
      · have hzx2 : ¬ r z < r y := fun hzy => hl (by omega) hzy
        exact .inr (hr (by omega))
    rcases which with hzx|hzy
    · subst z
      have hh : Right I S r c x := by
        by_contra nf
        have hl' : Left I S r c x := side.resolve_right nf
        simp [slot,hl',nf] at h
      obtain ⟨f,t,hf,hc,ht,hx',hxt⟩ := hh
      rw [unique_right g hr ho he hf hx hy hx' ht hxy hxt]
      exact hc
    · subst z
      have hh : Left I S r c y := by
        by_contra nf
        simp [slot,nf] at h
      obtain ⟨f,t,hf,hc,ht,hy',hty⟩ := hh
      rw [unique_left g hr ho he hf hx hy ht hy' hxy hty]
      exact hc

def emptyKey : Col U n → ℕ
| none => 1
| some (_,true) => 0
| some (_,false) => 2

lemma keys (g : Simple I) (hr : Function.Injective r) (ho : PathOrder I S r) :
    ∃ k : Col U n → ℕ, (∀ c, KeySpec I S r c (k c)) ∧
      ∀ c, ¬active I S c → k c = emptyKey c := by
  classical
  have ex (c : Col U n) : ∃ k, KeySpec I S r c k ∧ (¬active I S c → k = emptyKey c) := by
    by_cases ha : active I S c
    · obtain ⟨z,hz⟩ := column_star g c
      exact ⟨_,active_slot g hr ho c z hz ha, fun hn => False.elim (hn ha)⟩
    · refine ⟨emptyKey c,?_,fun _ => rfl⟩
      intro e he x y _ _ _
      have ht : emptyKey c ≤ 2 := by
        rcases c with _|⟨a,b⟩
        · exact Nat.succ_le_succ (Nat.zero_le _)
        · cases b <;> simp [emptyKey]
      exact ⟨fun h => False.elim (ha ⟨e,he,h⟩),fun _ => by omega⟩
  exact ⟨fun c => (ex c).choose,fun c => (ex c).choose_spec.1,fun c => (ex c).choose_spec.2⟩

#print axioms Codes.Graph.necessary
#print axioms Codes.Graph.keys

/-- Distinguish ties by an arbitrary initial labelling and then compress all
    ranks. No hidden assumption that a desired order exists. -/
theorem refine_order {A : Type} [Fintype A] (k : A → ℕ) :
    ∃ p : A → ℕ, Function.Injective p ∧ (∀ x, p x < Fintype.card A) ∧
      ∀ x y, k x < k y → p x < p y := by
  classical
  let ix := Fintype.equivFin A
  let h (x : A) := k x * Fintype.card A + (ix x).val
  have ord (x y : A) (hl : k x < k y) : h x < h y := by
    have hc := Nat.mul_le_mul_right (Fintype.card A) (Nat.succ_le_of_lt hl)
    rw [Nat.succ_mul] at hc
    have hx := (ix x).isLt
    unfold h;omega
  have hinj : Function.Injective h := by
    intro x y he
    have hxy : k x = k y := by
      rcases lt_trichotomy (k x) (k y) with l|l|l
      · exact False.elim ((ord x y l).ne he)
      · exact l
      · exact False.elim ((ord y x l).ne he.symm)
    apply ix.injective
    apply Fin.ext
    unfold h at he
    rw [hxy] at he
    omega
  let prevs (x : A) := Finset.univ.filter fun y => h y < h x
  let p (x : A) := (prevs x).card
  have strict (x y : A) (hl : h x < h y) : p x < p y := by
    have ss : prevs x ⊆ prevs y := by
      intro z hz
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,lt_trans (Finset.mem_filter.mp hz).2 hl⟩
    exact Finset.card_lt_card ((Finset.ssubset_iff_of_subset ss).mpr
      ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hl⟩,by simp [prevs]⟩)
  refine ⟨p,?_,?_,fun x y l => strict x y (ord x y l)⟩
  · intro x y he
    rcases lt_trichotomy (h x) (h y) with hl|hl|hl
    · exact False.elim ((strict x y hl).ne he)
    · exact hinj hl
    · exact False.elim ((strict y x hl).ne he.symm)
  · intro x
    have hs : prevs x ⊆ Finset.univ := Finset.subset_univ _
    have ht := Finset.card_lt_card ((Finset.ssubset_iff_of_subset hs).mpr
      ⟨x,Finset.mem_univ _,by simp [prevs]⟩)
    simpa [p] using ht

theorem sufficient [Fintype U] (g : Simple I) (hf : LinearForest I S) :
    ∃ p : Col U n → ℕ, Function.Injective p ∧ (∀ x, p x < Fintype.card (Col U n)) ∧
      ∀ e, Consecutive p (D I e) ↔ S e := by
  classical
  obtain ⟨r,hr,ho⟩ := hf
  obtain ⟨k,hk,h0⟩ := keys g hr ho
  obtain ⟨p,hp,hb,hm⟩ := refine_order k
  refine ⟨p,hp,hb,fun e => ⟨?_,?_⟩⟩
  · intro h
    by_contra he
    have h1 (b : Bool) : D I e (priv e b) = true := (private_iff I e e b).mpr rfl
    have hi (b : Bool) : ¬active I S (priv e b) := by
      rintro ⟨f,hf,hc⟩
      have := (private_iff _ _ _ _).mp hc
      subst f;contradiction
    have hn : ¬active I S none := by
      rintro ⟨f,_,hc⟩
      rw [no_ref] at hc
      contradiction
    have hl := h _ _ (h1 true) (h1 false) none
      (hm _ _ (by rw [h0 _ (hi true),h0 _ hn];exact Nat.zero_lt_succ 0))
      (hm _ _ (by rw [h0 _ hn,h0 _ (hi false)];exact Nat.lt_succ_self 1))
    rw [no_ref] at hl; contradiction
  · intro he
    obtain ⟨u,v,hn,hend⟩ := g.ends e
    have hu := (hend u).mpr (.inl rfl)
    have hv := (hend v).mpr (.inr rfl)
    have hw : ∃ x y, I x e = true ∧ I y e = true ∧ r x < r y := by
      rcases lt_trichotomy (r u) (r v) with l|l|l
      · exact ⟨u,v,hu,hv,l⟩
      · exact False.elim (hn (hr l))
      · exact ⟨v,u,hv,hu,l⟩
    obtain ⟨x,y,hx,hy,hxy⟩ := hw
    have eq (a : Col U n) := hk a e he x y hx hy hxy
    intro a b ha hb c hac hcb
    have la : k a ≤ k c := le_of_not_gt fun h => (hm _ _ h).not_ge hac.le
    have lb : k c ≤ k b := le_of_not_gt fun h => (hm _ _ h).not_ge hcb.le
    exact (eq c).mpr ⟨le_trans ((eq a).mp ha).1 la, le_trans lb ((eq b).mp hb).2⟩

#print axioms Codes.Graph.refine_order
#print axioms Codes.Graph.sufficient
end
end Codes.Graph

