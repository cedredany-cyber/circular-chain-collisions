import CostPacket

/-!
Executable integer evaluator for explicit layouts. The graph incidence,
step labels, index lists and record descriptors are inputs. Layout theorems
below relate those descriptors to the mathematical labelling of the graph.
-/
namespace SignedWalk.Circle.Radix.Size.Work
set_option autoImplicit false
set_option maxHeartbeats 2600000

open Codes.Graph ProdCost
structure Desc where
  src : ℕ
  dst : ℕ
  kind : ℤ ⊕ ℕ
deriving Repr

def emitBar (D e : ℕ) (rho : ℤ) (f : ℕ → Output) (a : Desc) : Serial.Bar :=
  let v := match a.kind with
    | .inl r => barOp D r e
    | .inr i => barOp D rho (f i).num
  ⟨a.src,a.dst,v.val.toNat⟩

def assemble (k m D g c : ℕ) (a b rho : ℤ) (f : ℕ → Output)
    {r : ℕ} (d : Fin r → Desc) : Serial.Packet :=
  let seed := f 0
  let e := seed.v.d.toNat
  let cols := fun i => if i=0 then seed else f i
  ⟨k+2,k+m+6,m,(scaleOp c D e).val.toNat,(levelOp k c D e g a b).val.toNat,
    List.ofFn (fun j => emitBar D e rho cols (d j))⟩

variable {U : Type} {n : ℕ}
def launch (G : Inc U n) (same : Col U n → Col U n → Bool)
    (cs : List (Codes.Row (Var U n) (Idx U n))) (vs : List (Visible U n))
    (o : ℕ → Col U n) (k m c : ℕ) (a b rho : ℤ) {r : ℕ} (d : Fin r → Desc) :=
  let J := cs.length+vs.length
  let D₀ := 1000000*(m+1)
  let D := (stair D₀ 128 J).1
  let g := (stair 128 128 vs.length).1
  let T := 1000*m*D
  let p := pick T (width m J)
  let f := fun i => makeColumn D₀ T p G same cs vs (o i)
  assemble k m D g c a b rho f d

noncomputable section
open scoped Classical
variable {k c H m : ℕ} (b : Bank k c H)

def kind (e : DTree.Bar k m) : ℤ ⊕ ℕ :=
  match e.val.1,e.val.2 with
  | .inl i, .inl j => .inl (b.read (252*Bars.segment IntegerBars.ω (k-1) i.val j.val))
  | .inl _, .inr v => .inl (b.read (DTree.radial k v))
  | .inr _, .inr (.inl r) => .inr (r.val-1)
  | .inr _, .inr (.inr j) => .inl (b.read (if j=0 then 373*Bars.a/Bars.c
      else if j=2 then 365 else 348*Bars.H/Bars.c))
  | .inr _, .inl _ => .inl 0

def describe (e : DTree.Bar k m) : Desc :=
  let p := Serial.endpoints k m e
  ⟨p.1.val,p.2.val,kind b e⟩

variable {V C W : Type} (A : Code V C W)
lemma emit_correct (e : DTree.Bar k A.m) :
    emitBar (den A) (ec A) (b.read Bars.R₀) (run A (chosen A)) (describe b e) =
      let p := Serial.endpoints k A.m e
      (⟨p.1.val,p.2.val,(writeBar A b e).val.toNat⟩ : Serial.Bar) := by
  rcases e with ⟨⟨i|x,j|y⟩,h⟩
  · rfl
  · rfl
  · exact False.elim h
  · rcases y with u|v
    · rfl
    · simp only [emitBar,describe,kind,writeBar,fixedBar]
      split_ifs <;> rfl

lemma assemble_eq (hm : 0 < A.m) :
    assemble k A.m (den A) (gnum A) c (b.read (headT k)) (b.read (slope k))
      (b.read Bars.R₀) (run A (chosen A)) (fun i => describe b (Serial.enum k A.m i)) =
      packet A b := by
  have he : (run A (chosen A) 0).v.d.toNat = ec A := by
    rw [(column_cost A _ (admissible A hm).2 0 hm).2.2.1,Int.toNat_natCast];rfl
  have hf : (fun i => if i=0 then run A (chosen A) 0 else run A (chosen A) i) =
      run A (chosen A) := by funext i;split <;> simp [*]
  simp only [assemble,packet,he,hf,emit_correct,outputT]

/-- The arithmetic implementation agrees with the exact packet. This
uses an input layout, not a computation of a finite type enumeration. -/
theorem launch_correct (G : Inc U n) (same : Col U n → Col U n → Bool)
    (hs : ∀ x y, same x y = true ↔ x=y)
    (B : Code (Var U n) (Idx U n) (Visible U n))
    (hf : B.φ = formula G) (hv : B.out = Codes.Graph.view) (hm : 0 < B.m) :
    launch G same B.cs B.vs B.order k B.m c (b.read (headT k)) (b.read (slope k))
        (b.read Bars.R₀) (fun i => describe b (Serial.enum k B.m i)) =
      packet B b := by
  have hj : B.cs.length+B.vs.length = Jn B := by simp [Jn,Code.core,Code.aux]
  have hv' : B.vs.length = B.aux.length := by simp [Code.aux]
  have hg : (stair 128 128 B.vs.length).1 = gnum B := by rw [hv'];exact (setup B).2.1
  have hex : (fun i => makeColumn (1000000*(B.m+1)) (Dstar B) (chosen B) G
      same B.cs B.vs (B.order i)) = run B (chosen B) :=
    funext (makeColumn_correct B G hf hv same hs _)
  simp only [launch,hg,hj,(setup B).1]
  rw [← assemble_eq b B hm,←hex]
  rfl
#print axioms emit_correct
#print axioms assemble_eq
#print axioms launch_correct
end

end SignedWalk.Circle.Radix.Size.Work

