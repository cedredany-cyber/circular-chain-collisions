import Mathlib.Data.Nat.Bits
import Mathlib.Tactic.Ring

/-!
A self-delimiting binary format. Encode a natural number in little-endian
order, preceding every bit by true, and end with false. In particular zero
has the single-bit code false. The graph header gives ambient dimension,
vertex count, step count, scale, threshold and bar count. Each bar carries
its two labelled endpoint indices and its positive integral length.

The decoder recovers the packet and leaves any remaining input untouched.
Malformed input need not be canonical. Only emitted words form the code.
-/
namespace SignedWalk.Circle.Radix.Serial
set_option autoImplicit false
set_option maxHeartbeats 2400000

abbrev Bits := List Bool

structure Bar where
  src : ℕ
  dst : ℕ
  span : ℕ
deriving DecidableEq, Repr

structure Packet where
  dim : ℕ
  vertices : ℕ
  steps : ℕ
  scale : ℕ
  threshold : ℕ
  bars : List Bar
deriving DecidableEq, Repr

def stuff : Bits → Bits → Bits
  | [], t => false :: t
  | b::bs, t => true :: b :: stuff bs t

def emit (n : ℕ) (t : Bits) := stuff n.bits t

def take : Bits → Option (ℕ × Bits)
  | false::t => some (0,t)
  | true::b::t => do
    let (a,t') ← take t
    return (Nat.bit b a,t')
  | _ => none

@[simp] theorem take_emit (n : ℕ) (t : Bits) : take (emit n t) = some (n,t) := by
  induction n using Nat.binaryRec' with
  | zero => rfl
  | bit b n h ih =>
    unfold emit at ih ⊢
    rw [Nat.bits_append_bit n b h,stuff,take,ih]
    rfl

theorem bits_bounded (n : ℕ) {w : ℕ} (h : n < 2^w) : n.bits.length ≤ w := by
  induction n using Nat.binaryRec' generalizing w with
  | zero => simp
  | bit b n h' ih =>
    rw [Nat.bits_append_bit n b h',List.length_cons]
    cases w with
    | zero =>
      have hz := Nat.bit_ne_zero_iff.mpr h'
      simp only [pow_zero] at h
      omega
    | succ w =>
      apply Nat.succ_le_succ
      apply ih
      rw [pow_succ,Nat.bit_val] at h
      omega

@[simp] lemma stuff_length (b t : Bits) :
    (stuff b t).length = 2*b.length + 1 + t.length := by
  induction b with
  | nil => simp [stuff,Nat.add_comm]
  | cons b bs ih =>
    rw [stuff,List.length_cons,List.length_cons,ih,List.length_cons]
    omega

@[simp] lemma emit_length (n : ℕ) (t : Bits) :
    (emit n t).length = 2*n.bits.length + 1 + t.length := stuff_length _ _

@[simp] lemma stuff_append (b t u : Bits) : stuff b t ++ u = stuff b (t ++ u) := by
  induction b with
  | nil => rfl
  | cons b bs ih => simp only [stuff,List.cons_append,ih]

@[simp] lemma emit_append (n : ℕ) (t u : Bits) : emit n t ++ u = emit n (t ++ u) :=
  stuff_append _ _ _

def packBars : List Bar → Bits → Bits
  | [], t => t
  | b::bs, t => emit b.src (emit b.dst (emit b.span (packBars bs t)))

def takeBars : ℕ → Bits → Option (List Bar × Bits)
  | 0, t => some ([],t)
  | n+1, t => do
    let (x,s) ← take t
    let (y,u) ← take s
    let (z,v) ← take u
    let (bs,w) ← takeBars n v
    return (⟨x,y,z⟩ :: bs,w)

@[simp] lemma packBars_append (bs : List Bar) (t u : Bits) :
    packBars bs t ++ u = packBars bs (t ++ u) := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp only [packBars,emit_append,ih]

@[simp] theorem takeBars_pack (bs : List Bar) (t : Bits) :
    takeBars bs.length (packBars bs t) = some (bs,t) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp [packBars,takeBars,ih]

def write (p : Packet) (t : Bits) :=
  emit p.dim (emit p.vertices (emit p.steps (emit p.scale (emit p.threshold
    (emit p.bars.length (packBars p.bars t))))))

def encode (p : Packet) := write p []
def decode (b : Bits) : Option (Packet × Bits) := do
  let (d,b) ← take b
  let (v,b) ← take b
  let (m,b) ← take b
  let (q,b) ← take b
  let (t,b) ← take b
  let (n,b) ← take b
  let (es,tail) ← takeBars n b
  return (⟨d,v,m,q,t,es⟩,tail)

theorem decode_write (p : Packet) (tail : Bits) :
    decode (write p tail) = some (p,tail) := by
  simp [decode,write]

theorem decode_append (p : Packet) (tail : Bits) :
    decode (encode p ++ tail) = some (p,tail) := by
  rw [show encode p ++ tail = write p tail by simp [encode,write],decode_write]

theorem decode_encode (p : Packet) : decode (encode p) = some (p,[]) :=
  decode_write p []

theorem injective : Function.Injective encode := by
  intro p q eq
  have h := congrArg decode eq
  rw [decode_encode,decode_encode] at h
  exact congrArg Prod.fst (Option.some.inj h)

theorem prefix_free {p q : Packet} {t : Bits} (h : encode p ++ t = encode q) :
    p=q ∧ t=[] := by
  have e := congrArg decode h
  rw [decode_append,decode_encode] at e
  exact Prod.mk.inj (Option.some.inj e)

#print axioms decode_append
#print axioms injective
#print axioms prefix_free

/-- Width bounds in bits. Endpoints are zero-based. -/
def ValidBar (v b : ℕ) (e : Bar) : Prop :=
  e.src < v ∧ e.dst < v ∧ 0 < e.span ∧ e.span ≤ 2^b

lemma digits_small (x : ℕ) : x.bits.length ≤ x := bits_bounded _ Nat.lt_two_pow_self
lemma digits_le (x : ℕ) {b : ℕ} (h : x ≤ 2^b) : x.bits.length ≤ b+1 := by
  apply bits_bounded
  rw [pow_succ]
  have hp : 0 < (2:ℕ)^b := Nat.pow_pos (by decide)
  omega

/-- 2 times the sum of widths, plus one terminator per integer. -/
def edgeCost (v b : ℕ) := 2*(v+v+(b+1))+3

theorem packBars_length {v b : ℕ} (bs : List Bar)
    (h : ∀ a ∈ bs, ValidBar v b a) (t : Bits) :
    (packBars bs t).length ≤ bs.length * edgeCost v b + t.length := by
  induction bs with
  | nil => simp [packBars]
  | cons a bs ih =>
    obtain ⟨hl,hr,_,he⟩ := h a (by simp)
    have h₁ := (digits_small _).trans hl.le
    have h₂ := (digits_small _).trans hr.le
    have h₃ := digits_le _ he
    have L := ih (fun x hx ↦ h x (List.mem_cons_of_mem _ hx))
    simp only [packBars,emit_length,List.length_cons,Nat.succ_mul]
    unfold edgeCost at *
    omega

def budget (dim v m N ℓ t : ℕ) :=
  2*(dim+v+m+(ℓ+1)+(ℓ*dim+t+1)+N) + 6 + N*edgeCost v (ℓ+t+1)

theorem encoded_length (p : Packet) {N ℓ t : ℕ}
    (hQ : p.scale ≤ 2^ℓ) (hT : p.threshold ≤ 2^(ℓ*p.dim+t)) (hc : p.bars.length ≤ N)
    (he : ∀ a ∈ p.bars, ValidBar p.vertices (ℓ+t+1) a) :
    (encode p).length ≤ budget p.dim p.vertices p.steps N ℓ t := by
  have hd := digits_small p.dim
  have hv := digits_small p.vertices
  have hm := digits_small p.steps
  have hq := digits_le _ hQ
  have ht := digits_le _ hT
  have hn := (digits_small _).trans hc
  have hb := packBars_length p.bars he []
  have hc' := Nat.mul_le_mul_right (edgeCost p.vertices (ℓ+t+1)) hc
  simp only [encode,write,emit_length,budget]
  simp only [List.length_nil] at hb
  omega

#print axioms bits_bounded
#print axioms encoded_length

end SignedWalk.Circle.Radix.Serial

