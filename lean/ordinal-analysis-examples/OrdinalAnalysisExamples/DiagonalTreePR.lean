import OrdinalAnalysisExamples.DiagonalReceipts
import OrdinalAnalysisExamples.RecursiveOrderPR
import OrdinalAnalysisExamples.OrdinalRankCoverage

/-! First-success receipt tree, actual uniform primitive-recursive
validation and rooted forest construction. The source target's tests
are PR (the preceding module canonically converts recursive targets).
-/
set_option autoImplicit false
set_option warningAsError true
namespace OrdinalProperties.Diagonal
open Aperture Bridge Aperture.ComputabilityBridge
open OrdinalProperties.OrdinalRank Ordinal

def encodeNode (x : Node) : Nat := Nat.pair (2*x.program) (Encodable.encode x.packets)+1

def encodedNodePair (p : Nat × List Nat) : Nat := encodeNode ⟨p.1,p.2⟩

theorem encodedNodePairPR : Primrec encodedNodePair :=
  Primrec.succ.comp (Primrec₂.natPair.comp
    (Primrec.nat_mul.comp (Primrec.const 2) Primrec.fst) (Primrec.encode.comp Primrec.snd))

/-- One checked-record step factors the two option binds. -/
def checkedStep (A : Target) (e : Nat) (i : Nat) (p : List Nat)
    (old : Option (Option Nat)) : Option (Option Nat) :=
  do
    let o ← old
    let a ← receipt e (encodeNode ⟨e,p⟩) i
    if A.legal a && (match o with | none => true | some b => A.less a b)
    then some (some a) else none

theorem checkedStepPR (A : Target) (lp : Primrec A.legal) (bp : Primrec₂ A.less) :
    Primrec (fun x : Nat × Nat × List Nat × Option (Option Nat) =>
      checkedStep A x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  unfold checkedStep
  let e : Primrec (Prod.fst : Nat × Nat × List Nat × Option (Option Nat) → Nat) := Primrec.fst
  let i := Primrec.fst.comp (Primrec.snd : Primrec (Prod.snd : Nat × Nat × List Nat × Option (Option Nat) → Nat × List Nat × Option (Option Nat)))
  let p := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd : Primrec (Prod.snd : Nat × Nat × List Nat × Option (Option Nat) → Nat × List Nat × Option (Option Nat))))
  let o := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd : Primrec (Prod.snd : Nat × Nat × List Nat × Option (Option Nat) → Nat × List Nat × Option (Option Nat))))
  let receiptCode := receiptPR.comp (e.pair ((encodedNodePairPR.comp (e.pair p)).pair i))
  apply Primrec.option_bind o
  unfold Primrec₂
  apply Primrec.option_bind (receiptCode.comp Primrec.fst)
  unfold Primrec₂
  let old := Primrec.snd.comp (Primrec.fst : Primrec (Prod.fst : ((Nat × Nat × List Nat × Option (Option Nat)) × Option Nat) × Nat → (Nat × Nat × List Nat × Option (Option Nat)) × Option Nat))
  let label : Primrec (Prod.snd : ((Nat × Nat × List Nat × Option (Option Nat)) × Option Nat) × Nat → Nat) := Primrec.snd
  let test := Primrec.option_casesOn old (Primrec.const true)
    (bp.comp (label.comp Primrec.fst) Primrec.snd).to₂
  apply Primrec.of_eq (Primrec.cond (Primrec.and.comp (lp.comp label) test)
    (Primrec.option_some.comp (Primrec.option_some.comp label)) (Primrec.const none))
  rintro ⟨⟨x,o⟩,a⟩
  cases o <;> simp

theorem checkedPR (A : Target) (lp : Primrec A.legal) (bp : Primrec₂ A.less) :
    Primrec₂ (checked actualReceipts A encodeNode) := by
  unfold Primrec₂
  have step := checkedStepPR A lp bp
  have comp : Primrec (fun args : (Nat × List Nat) × (Nat × List Nat × Option (Option Nat)) =>
      checkedStep A args.1.1 args.2.1 args.2.2.1 args.2.2.2) :=
    step.comp ((Primrec.fst.comp Primrec.fst).pair Primrec.snd)
  apply Primrec.of_eq (Primrec.list_rec Primrec.snd (Primrec.const (some none)) comp.to₂)
  intro ⟨e,p⟩
  induction p with
  | nil => rfl
  | cons i p ih =>
    change List.rec (motive := fun _ => Option (Option Nat)) (some none) (fun b l ih => checkedStep A e b l ih) p = checked actualReceipts A encodeNode e p at ih
    change checkedStep A e i p (List.rec (motive := fun _ => Option (Option Nat)) (some none) (fun b l ih => checkedStep A e b l ih) p) = checked actualReceipts A encodeNode e (i::p)
    rw [ih]
    rfl

theorem validPR (A : Target) (lp : Primrec A.legal) (bp : Primrec₂ A.less) :
    Primrec₂ (fun e p => (checked actualReceipts A encodeNode e p).isSome) :=
  Primrec.option_isSome.comp (checkedPR A lp bp)

#print axioms checkedPR
#print axioms validPR
end OrdinalProperties.Diagonal
