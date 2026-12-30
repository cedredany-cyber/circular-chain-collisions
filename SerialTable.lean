import Serial
import SizeScale
import Mathlib.Data.List.FinRange

/-!
Serialize an arbitrary finite table of labelled bars. The finite type of
bars has no duplicate endpoint pairs. An enumeration is supplied explicitly,
so it can be chosen independently of the order of the movable bars.
The packet is not the object passed to the proof of correctness: the claims
below recover every input datum from the output bits.
-/
namespace SignedWalk.Circle.Radix.Serial
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

lemma floor_exact {x : ℝ} {a : ℕ} (h : Size.Fits a x) :
    (⌊x⌋₊ : ℝ) = x ∧ 0 < ⌊x⌋₊ ∧ ⌊x⌋₊ ≤ 2^a := by
  obtain ⟨z,rfl,hz,he⟩ := h
  have hn : (z.toNat : ℤ) = z := Int.toNat_of_nonneg hz.le
  have eq : (z.toNat : ℝ) = (z : ℝ) := by exact_mod_cast hn
  rw [←eq,Nat.floor_natCast]
  exact ⟨rfl,by omega,by exact_mod_cast (show (z.toNat:ℤ) ≤ 2^a by rwa [hn])⟩

variable {E : Type} {v r : ℕ}
def ends (b : Bar) := (b.src,b.dst)

def item (p : E → Fin v × Fin v) (d : E → ℝ) (i : E) : Bar :=
  ⟨(p i).1.val, (p i).2.val, ⌊d i⌋₊⟩

def table (p : E → Fin v × Fin v) (d : E → ℝ) (order : Fin r ≃ E) : List Bar :=
  List.ofFn fun i ↦ item p d (order i)

lemma table_length (p : E → Fin v × Fin v) (d : E → ℝ) (order : Fin r ≃ E) :
    (table p d order).length = r := List.length_ofFn

lemma table_mem (p : E → Fin v × Fin v) (d : E → ℝ) (order : Fin r ≃ E) (b : Bar) :
    b ∈ table p d order ↔ ∃ i : E, item p d i = b := by
  rw [table,List.mem_ofFn]
  exact ⟨fun ⟨j,h⟩ ↦ ⟨order j,h⟩,
    fun ⟨i,h⟩ ↦ ⟨order.symm i,by simpa only [Equiv.apply_symm_apply] using h⟩⟩

lemma table_simple (p : E → Fin v × Fin v) (d : E → ℝ) (order : Fin r ≃ E)
    (inj : Function.Injective p) : ((table p d order).map ends).Nodup := by
  rw [table,List.map_ofFn,List.nodup_ofFn]
  intro i j h
  have h₁ : (p (order i)).1.val = (p (order j)).1.val := congrArg Prod.fst h
  have h₂ : (p (order i)).2.val = (p (order j)).2.val := congrArg Prod.snd h
  exact order.injective (inj (Prod.ext (Fin.ext h₁) (Fin.ext h₂)))

lemma table_valid (p : E → Fin v × Fin v) (d : E → ℝ) (order : Fin r ≃ E)
    {b : ℕ} (fit : ∀ i, Size.Fits b (d i)) :
    ∀ x ∈ table p d order, ValidBar v b x := by
  intro x hx
  obtain ⟨i,rfl⟩ := (table_mem p d order x).mp hx
  exact ⟨(p i).1.isLt,(p i).2.isLt,(floor_exact (fit i)).2⟩

lemma table_exact (p : E → Fin v × Fin v) (d : E → ℝ) (order : Fin r ≃ E)
    {b : ℕ} (fit : ∀ i, Size.Fits b (d i)) (x : Bar) :
    x ∈ table p d order ↔
      ∃ i : E, x.src = (p i).1.val ∧ x.dst = (p i).2.val ∧ (x.span:ℝ) = d i := by
  rw [table_mem]
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨i,rfl,rfl,(floor_exact (fit i)).1⟩
  · rintro ⟨i,hx,hy,hz⟩
    have hh : ⌊d i⌋₊ = x.span := Nat.cast_injective (R:=ℝ)
      ((floor_exact (fit i)).1.trans hz.symm)
    refine ⟨i,?_⟩
    cases x
    simp only [item,Bar.mk.injEq]
    exact ⟨hx.symm,hy.symm,hh⟩

/-- Correctness is stated for any enumeration, including one shared among
all permutations of the movable bars. -/
def packet (k m Q : ℕ) (T : ℝ) (p : E → Fin v × Fin v) (d : E → ℝ)
    (enum : Fin r ≃ E) : Packet :=
  ⟨k+2,v,m,Q,⌊T⌋₊,table p d enum⟩

structure Exact (k m Q : ℕ) (T : ℝ) (p : E → Fin v × Fin v) (d : E → ℝ)
    (count : ℕ) (out : Packet) : Prop where
  dim : out.dim = k+2
  vertices : out.vertices = v
  steps : out.steps = m
  scale : out.scale = Q
  threshold : (out.threshold:ℝ) = T
  pos : 0 < out.threshold
  bars : out.bars.length = count
  once : (out.bars.map ends).Nodup
  inside : ∀ b ∈ out.bars, b.src < v ∧ b.dst < v ∧ 0 < b.span
  weighted : ∀ b, b ∈ out.bars ↔
    ∃ i : E, b.src = (p i).1.val ∧ b.dst = (p i).2.val ∧ (b.span:ℝ) = d i

theorem packet_exact (k m Q : ℕ) {T : ℝ} (p : E → Fin v × Fin v) (d : E → ℝ)
    (enum : Fin r ≃ E) {u w : ℕ}
    (ht : Size.Fits u T) (fit : ∀ i, Size.Fits w (d i)) (inj : Function.Injective p) :
    Exact k m Q T p d r (packet k m Q T p d enum) := by
  refine ⟨rfl,rfl,rfl,rfl,(floor_exact ht).1,(floor_exact ht).2.1,table_length p d enum,
    table_simple p d enum inj,?_,table_exact p d enum fit⟩
  intro b hb
  obtain ⟨hs,hd,hl,_⟩ := table_valid p d enum fit b hb
  exact ⟨hs,hd,hl⟩

theorem packet_bound (k m Q : ℕ) {T : ℝ} (p : E → Fin v × Fin v) (d : E → ℝ)
    (enum : Fin r ≃ E) {N ℓ t : ℕ}
    (hu : Q ≤ 2^ℓ) (ht : Size.Fits (ℓ*(k+2)+t) T)
    (fit : ∀ i, Size.Fits (ℓ+t+1) (d i)) (size : r ≤ N) :
    (encode (packet k m Q T p d enum)).length ≤ budget (k+2) v m N ℓ t := by
  have count : (packet k m Q T p d enum).bars.length ≤ N :=
    (table_length p d enum).le.trans size
  exact encoded_length _ hu (floor_exact ht).2.2 count (table_valid p d enum fit)

#print axioms floor_exact
#print axioms packet_exact
#print axioms packet_bound

end
end SignedWalk.Circle.Radix.Serial

