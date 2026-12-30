import StockOriginalLaunchIngress
import SourceProofTransport.Indexed.StockIndexedUnifiedBadTotal

set_option autoImplicit false
set_option warningAsError true
namespace Aperture.PRA.StockLegacyRootCursor
open Bridge Code
open StockTheoryLeafEnvelope (Root)
open StockLazyShellLocal (canonicalRoot rootHandle)
open StockIndexedCutTree (Frame)
open StockIndexedUnifiedBadTotal (contradiction source01)
open StockIndexedUnifiedFiniteWords (commandWord)
open StockIndexedUnifiedPRSourceArena (sourceEncoding sourceKey)
open Aperture.Tier.RigidLazyCompiler.SourceCodes (proof)
open StockIndexedUnifiedPRPaint (pushPR runPush termWord)
open StockIndexedUnifiedPRPaintThin (constantExact)
open StockIndexedUnifiedPRScaffold (nodeCode vec)

open Z3Source (Pf Ctx infer)

def pack {k : Nat} : List (PR k) → PR k
  | [] => .zero
  | x::xs => pushPR x (pack xs)

def mk {k : Nat} (tag : Nat) (xs : List (PR k)) : PR k :=
  pushPR (StockIndexedUnifiedPRPaintThin.constant tag) (pack xs)

theorem pack_run {k : Nat} (xs : List (PR k)) (a : Fin k → Nat) :
    (pack xs).eval a = vec (xs.map fun p => p.eval a) := by
  induction xs with
  | nil => rfl
  | cons x r h => rw [pack,runPush,h]; rfl

theorem mk_run {k : Nat} (tag : Nat) (xs : List (PR k)) (a : Fin k → Nat) :
    (mk tag xs).eval a = nodeCode tag (xs.map fun p => p.eval a) := by
  rw [mk,runPush,constantExact,pack_run]
  rfl

def expr {k : Nat} : RichGentzen.E → PR k
  | .p s n => mk 0 [StockIndexedUnifiedPRPaintThin.constant s,StockIndexedUnifiedPRPaintThin.constant n]
  | .slot i => mk 1 [StockIndexedUnifiedPRPaintThin.constant i]
  | .zero => mk 2 []
  | .succ a => mk 3 [expr a]
  | .add a b => mk 4 [expr a,expr b]
  | .mul a b => mk 5 [expr a,expr b]
  | .abs s a => mk 6 [StockIndexedUnifiedPRPaintThin.constant s,expr a]
  | .bot => mk 7 []
  | .eq a b => mk 8 [expr a,expr b]
  | .ap a b => mk 9 [expr a,expr b]
  | .neg a => mk 10 [expr a]
  | .conj a b => mk 11 [expr a,expr b]
  | .all s a => mk 12 [StockIndexedUnifiedPRPaintThin.constant s,expr a]

theorem expr_run {k : Nat} (x : RichGentzen.E) (a : Fin k → Nat) :
    (expr x).eval a = termWord x := by
  induction x <;> simp_all only [expr,termWord,mk_run,constantExact,List.map_cons,List.map_nil]

def equation : RichGentzen.E := RichGentzen.E.equality .nat .zero (.succ .zero)
def eqRole : StockIndexedCutTree.Role := ⟨[],[2,0]⟩
def frame : Frame := [⟨eqRole,.neg equation⟩]

theorem original_frame (p : Pf) (k : Nat) :
    canonicalRoot (source01 k p) contradiction = frame := by
  simp only [canonicalRoot,source01,RichGentzen.guards_empty,contradiction,List.map_nil,List.map_cons]
  rfl

def rolePR : PR 1 := mk 16 [.zero,pack [StockIndexedUnifiedPRPaintThin.constant 2,.zero]]
def signPR : PR 1 := mk 18 [expr equation]
def framePR : PR 1 := pack [mk 19 [rolePR,signPR]]
def readPR : PR 1 := mk 20 [.zero,rolePR,signPR]
def envPR : PR 1 := mk 57 [framePR,pack [mk 58 [readPR]]]
def handlePR : PR 1 := mk 136 [.proj 0,.zero,framePR]
def cmdPR : PR 1 := mk 85 [framePR,mk 33 [framePR,handlePR],envPR]

/-- Actual original source-authored negative one-seat command, no
input Handle or frame. -/
theorem source_cmd (p : Pf) (k : Nat) (hk : 1 < k)
    (h : infer (Ctx.empty k) p = some contradiction)
    (guards : {F : Frame} → StockLazyUnifiedFront.Guard (source01 k p) (source01 k p).context.length F → Nat) :
    let H := rootHandle (source01 k p) contradiction h (by simpa [source01,Ctx.empty] using hk)
    Aperture.Code.unary cmdPR (proof p) =
      commandWord (sourceEncoding (proof p) guards) (StockLazyUnifiedFront.seed H) := by
  intro H
  have key : H.source.path = [] := rfl
  let W := sourceEncoding (proof p) guards
  change _ = commandWord W (StockLazyUnifiedFront.seed H)
  rw [StockLazyUnifiedFront.seed,commandWord,StockIndexedUnifiedFiniteWords.codeWord]
  have handle : W.handle H = nodeCode 136 [proof p,0,StockIndexedUnifiedFiniteWords.frameWord frame] := by
    change sourceKey (proof p) H = _
    rw [sourceKey,key,original_frame]
    rfl
  rw [handle]
  have roof := original_frame p k
  rw [roof]
  let a := Aperture.Bridge.cons (proof p) Fin.elim0
  have z : (PR.zero : PR 1).eval a = 0 := rfl
  have p0 : (PR.proj 0 : PR 1).eval a = proof p := rfl
  let r := nodeCode 16 [0,vec [2,0]]
  let sn := nodeCode 18 [termWord equation]
  let f := vec [nodeCode 19 [r,sn]]
  have rr : rolePR.eval a = r := by
    unfold rolePR r
    simp only [mk_run,pack_run,constantExact,List.map_cons,List.map_nil,z]
  have ss : signPR.eval a = sn := by
    unfold signPR sn
    simp only [mk_run,expr_run,List.map_cons,List.map_nil]
  have ff : framePR.eval a = f := by
    unfold framePR f
    simp only [pack_run,mk_run,rr,ss,List.map_cons,List.map_nil]
  have re : readPR.eval a = nodeCode 20 [0,r,sn] := by
    unfold readPR
    simp only [mk_run,rr,ss,z,List.map_cons,List.map_nil]
  have hh : handlePR.eval a = nodeCode 136 [proof p,0,f] := by
    unfold handlePR
    simp only [mk_run,p0,z,ff,List.map_cons,List.map_nil]
  have ee : envPR.eval a = nodeCode 57 [f,vec [nodeCode 58 [nodeCode 20 [0,r,sn]]]] := by
    unfold envPR
    simp only [mk_run,pack_run,ff,re,List.map_cons,List.map_nil]
  change cmdPR.eval a = _
  unfold cmdPR
  simp only [mk_run,ff,hh,ee,List.map_cons,List.map_nil]
  simp only [StockIndexedUnifiedFiniteWords.frameWord,StockIndexedUnifiedFiniteWords.rowWord,
    StockIndexedUnifiedFiniteWords.roleWord,StockIndexedUnifiedFiniteWords.signWord,
    StockIndexedUnifiedFiniteWords.captureWord,StockIndexedUnifiedFiniteWords.envWords,
    StockIndexedUnifiedFiniteWords.cellWord,StockIndexedUnifiedFiniteWords.readWord,
    frame,eqRole,StockLazyUnifiedCell.Env.seed,StockLazyUnifiedCell.Env.lift,List.map_cons,List.map_nil]
  change nodeCode 85 [f,nodeCode 33 [f,nodeCode 136 [proof p,0,f]],
    nodeCode 57 [f,vec [nodeCode 58 [nodeCode 20 [0,r,sn]]]]] = _
  rfl

theorem cmd_model {M : Type} [Ops M] [Model M] (p : M) :
    StockWordFields.nth (at1 cmdPR p) 0 = (lit 85 : M) := by
  let a := push p Fin.elim0
  change StockWordFields.nth (eval cmdPR a) 0 = _
  unfold cmdPR mk
  rw [StockWordFields.push_model,StockWordFields.const_model]
  exact headCons _ _

#print axioms source_cmd
#print axioms cmd_model
end Aperture.PRA.StockLegacyRootCursor
