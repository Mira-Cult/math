import NativeInitialTrace
namespace NativeLongAsk.FinitePlan.Numeric
open Aperture.Bridge Aperture.Code Aperture.MarkerAddress

/- Exact historical constructor equations, from MarkerNativeCodec.lean
and MarkerNativeMacro.lean at da85e6fd16fcea5c760b9695de4c46ae76e3f8fc.
The numerical triangle uses Aperture.Batch.tri; the historical
batch_triangle theorem identifies this with its original triangle. -/
namespace HistoricalCodec
inductive Tree where
  | atom : Nat → Tree
  | fork : Tree → Tree → Tree
  deriving DecidableEq, Repr

def encNat : Nat → Tree := .atom

def encKind : Kind → Tree
  | .star => .atom 0
  | .arr a b => .fork (encKind a) (.fork (encKind b) (.atom 1))

def encTy : Ty → Tree
  | .var i => .fork (encNat i) (.atom 0)
  | .arr a b => .fork (encTy a) (.fork (encTy b) (.atom 1))
  | .all k b => .fork (encKind k) (.fork (encTy b) (.atom 2))
  | .lam k b => .fork (encKind k) (.fork (encTy b) (.atom 3))
  | .app f a => .fork (encTy f) (.fork (encTy a) (.atom 4))

def encTerm : NativeLongAsk.Term → Tree
  | .var i => .fork (encNat i) (.atom 0)
  | .lam a b => .fork (encTy a) (.fork (encTerm b) (.atom 1))
  | .app f a => .fork (encTerm f) (.fork (encTerm a) (.atom 2))
  | .gen k b => .fork (encKind k) (.fork (encTerm b) (.atom 3))
  | .spec f a => .fork (encTerm f) (.fork (encTy a) (.atom 4))
  | .ask f => .fork (encTerm f) (.atom 5)

def treeCode : Tree → Nat
  | .atom n => 2*n
  | .fork a b => 2*(Aperture.Batch.tri (treeCode a + treeCode b) + treeCode a)+1

def tCode (t : NativeLongAsk.Term) : Nat := treeCode (encTerm t)

theorem atomLitExact (n : Nat) : atomLit n = 2*n := by
  unfold atomLit unary atomPR
  rw [runAdd]
  change n+n=2*n
  omega

theorem forkLitExact (a b : Nat) : forkLit a b = 2*(Aperture.Batch.tri (a+b)+a)+1 := by
  unfold forkLit test forkPR
  rw [runInc,runOne]
  unfold nativePairPR
  change atomLit ((pair (.proj 1) (.proj 0)).eval (cons a (cons b Fin.elim0))) + 1 = _
  rw [atomLitExact,runPair]
  change 2 * Aperture.Batch.encode b a + 1 = _
  unfold Aperture.Batch.encode
  rw [Nat.add_comm b a]

theorem treeCodeAtom (n : Nat) : treeCode (.atom n) = atomLit n := (atomLitExact _).symm
theorem treeCodeFork (a b : Tree) : treeCode (.fork a b) = forkLit (treeCode a) (treeCode b) :=
  (forkLitExact _ _).symm

theorem kindCodeExact (k : Kind) : kindCode k = treeCode (encKind k) := by
  induction k with
  | star => rfl
  | arr a b ha hb => simp only [kindCode,encKind,treeCodeFork,treeCodeAtom,ha,hb]

theorem tyCodeExact (t : Ty) : tyCode t = treeCode (encTy t) := by
  induction t with
  | var i => simp only [tyCode,encTy,encNat,treeCodeFork,treeCodeAtom]; rfl
  | arr a b ha hb => simp only [tyCode,encTy,treeCodeFork,treeCodeAtom,ha,hb]
  | all k b hb | lam k b hb => simp only [tyCode,encTy,treeCodeFork,treeCodeAtom,kindCodeExact,hb]
  | app f a hf ha => simp only [tyCode,encTy,treeCodeFork,treeCodeAtom,hf,ha]

theorem tmCodeExact (t : NativeLongAsk.Term) : tmCode t = tCode t := by
  unfold tCode
  induction t with
  | var i => simp only [tmCode,encTerm,encNat,treeCodeFork,treeCodeAtom]; rfl
  | lam a b hb => simp only [tmCode,encTerm,treeCodeFork,treeCodeAtom,tyCodeExact,hb]
  | app f a hf ha => simp only [tmCode,encTerm,treeCodeFork,treeCodeAtom,hf,ha]
  | gen k b hb => simp only [tmCode,encTerm,treeCodeFork,treeCodeAtom,kindCodeExact,hb]
  | spec f a hf => simp only [tmCode,encTerm,treeCodeFork,treeCodeAtom,tyCodeExact,hf]
  | ask f hf => simp only [tmCode,encTerm,treeCodeFork,treeCodeAtom,hf]

/- These are the literal historical PR definitions from
MarkerNativeMacro.lean, with already extracted exact numeric
operations (tagPR, lookupPR, leftOfPR, rightOfPR). -/
def valuePR {k : Nat} (n : PR k) : PR k :=
  eqIf (tagPR n) (numeralPR 1) (numeralPR 1) (eqBit (tagPR n) (numeralPR 3))

def sourceModeStep : PR 2 :=
  let table : PR 2 := .proj 0
  let n : PR 2 := .proj 1
  let f := leftOfPR n
  let a := rightOfPR n
  let fv := valuePR f
  let av := valuePR a
  let tag := tagPR n
  let fl := lookupPR table n f
  let al := lookupPR table n a
  let appMode := eqIf fv (numeralPR 1)
    (eqIf av (numeralPR 1) (eqBit (tagPR f) (numeralPR 1)) al) fl
  let specMode := eqIf fv (numeralPR 1) (eqBit (tagPR f) (numeralPR 3)) fl
  let askMode := eqIf fv (numeralPR 1) (numeralPR 2) fl
  let v := chooseZero n .zero
    (eqIf tag (numeralPR 2) appMode
      (eqIf tag (numeralPR 4) specMode (eqIf tag (numeralPR 5) askMode .zero)))
  inc (pair v table)

def sourceModeTable : PR 1 := .recN .zero sourceModeStep
def rawModePR : PR 1 := hd (one sourceModeTable (inc (.proj 0)))
def quietPR : PR 1 := eqIf (one rawModePR (.proj 0)) (numeralPR 1) .zero (numeralPR 1)
def activePR : PR 1 := eqBit (one rawModePR (.proj 0)) (numeralPR 2)

def markerNative : Interface :=
  nativeInterface (macroPR quietPR sourceRelPR) (syntaxFlagPR .term) (syntaxFlagPR .macro)

theorem markerExact : markerNative = canonicalI quietPR := rfl
end HistoricalCodec

open HistoricalCodec
open Z3Source Z3Source.Diagram
open Aperture.Names Aperture.Names.Mixed Aperture.Names.Mixed.Numerics Aperture.Formula

/-- The exact historical numerical marker order at the original
initial-quiet code, provided by its finite actual receipt trace. -/
theorem historicalRootStock {k : Nat} (hk : 2 ≤ k) (t : NativeLongAsk.Term) (a : HType)
    (ht : HTyped k (fun _ => 0) [] t a) (hscope : tmScoped 0 0 t)
    (quiet : NativeLongAsk.Term)
    (htrace : LiteralSourceTrace (HistoricalCodec.tCode t) (HistoricalCodec.tCode quiet)) :
    ∃ p : Pf, infer (Ctx.empty k) p = some ⟨[],[WO (formula (beforeCodePR HistoricalCodec.markerNative (HistoricalCodec.tCode quiet)))]⟩ := by
  rw [← HistoricalCodec.tmCodeExact t] at htrace
  rw [HistoricalCodec.markerExact]
  exact hRootTraceStock hk t a ht hscope (HistoricalCodec.tCode quiet) htrace HistoricalCodec.quietPR

#print axioms HistoricalCodec.tmCodeExact
#print axioms historicalRootStock
end NativeLongAsk.FinitePlan.Numeric
