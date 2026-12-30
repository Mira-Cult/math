import SourceProofTransport.Indexed.StockIndexedUnifiedPRTableAt
import StockIndexedUnifiedPRModal

set_option warningAsError true
set_option autoImplicit false

namespace StockIndexedUnifiedPRRawThin
open Aperture.Bridge Aperture.Code Aperture.Batch
open RichGentzen StockIndexedCutTree
open StockTheoryLeafEnvelope (Root)
open StockLazyUnifiedCell (Env)
open StockLazyUnifiedCommand (Cmd)
open StockLazyUnifiedFront (Code next)
open StockLazyShellLocal (View)
open StockIndexedUnifiedBadPrefix (Cursor)
open StockIndexedUnifiedDeterministic (tryStep)
open StockArithmeticTerminal (badRoof)
open StockIndexedUnifiedPRScaffold (vec nodeCode valuePR)
open StockIndexedUnifiedPRPaint (pushPR runPush)
open StockIndexedUnifiedPRPaintThin (node2 node2Exact node3 node3Exact)
open StockIndexedUnifiedPRArithmetic
open StockIndexedUnifiedPRTable
open StockIndexedUnifiedPRTableAt
open StockIndexedUnifiedFiniteWords

def lensStep : PR 3 :=
  let w := PR.proj 0
  let t := PR.proj 1
  let g := PR.proj 2
  let read := field w 1
  let rest := priorPR w (field w 2) t
  let row := node2 19 (field read 2) (field read 3)
  let value := valuePR (field read 1) g
  matchTag w 21 (pair (pushPR row (one first rest)) (pushPR value (one second rest))) .zero

def lensModel (w t g : Nat) : Nat :=
  let f := inspectWord w
  let read := inspectWord (f 1)
  let rest := decode (inspectWord t (w-(f 2+1)))
  let row := nodeCode 19 [read 2,read 3]
  let value := inspectWord g (read 1)
  if f 0 = 21 then encode (encode row rest.1+1) (encode value rest.2+1) else 0

theorem lensRun (w t g : Nat) : run3 lensStep w t g = lensModel w t g := by
  unfold run3 lensStep lensModel
  simp only [matchTagRun,fieldRun,runPair,runPush,priorEval,runOne,runFirst,runSecond,
    valueRun,node2Exact,PR.eval]
  rfl

def LensRel {R : Root} {k : Nat} {C F : Frame} (W : ArenaWords R k) (g : Env (Code R k) k C F)
    (w r : Nat) : Prop :=
  ∀ {D : Frame} (lens : ThinMap F D), thinWord lens = w →
    r = encode (frameWord D) (vec (envWords W (g.pull lens)))

theorem lensLocal {R : Root} {k : Nat} {C F : Frame} (W : ArenaWords R k) (g : Env (Code R k) k C F)
    (w t : Nat) (all : OnTable (LensRel W g) w t) :
    LensRel W g w (run3 lensStep w t (vec (envWords W g))) := by
  intro D lens same
  subst w
  rw [lensRun]
  have sub {E : Frame} (l : ThinMap F E) (lt : thinWord l < thinWord lens) :=
    all (thinWord l) lt l rfl
  cases lens with
  | nil => rfl
  | cons p rest =>
    have tail := sub rest (inNodeStrict 21 _ _ (by simp))
    simp only [thinWord,readWord] at tail
    have atSlot : (envWords W g)[p.slot]? = some (cellWord W (g.read p)) := by
      rw [envWordsExact]
      exact StockIndexedUnifiedPRThin.selectedWord (cellWord W) g p
    simp [lensModel,thinWord,readWord,inspectNode,inspectVec,atSlot,decoded,frameWord,rowWord,
      envWords,Env.pull,vec,tail]

def rawLensPR : PR 2 := appendAt lensStep

theorem lensFromWord {R : Root} {k : Nat} {C F D : Frame} (W : ArenaWords R k)
    (g : Env (Code R k) k C F) (m : ThinMap F D) :
    test rawLensPR (thinWord m) (vec (envWords W g)) =
      encode (frameWord D) (vec (envWords W (g.pull m))) :=
  courseAtExact lensStep (vec (envWords W g)) (LensRel W g) (lensLocal W g) _ m rfl

def rawExecThinPR : PR 1 :=
  let f := field (PR.proj 0)
  let amb := f 1
  let code := f 2
  let body := field code 2
  let old := field (f 3) 2
  let finish := fun lens tag child =>
    let pair := two rawLensPR lens old
    let lex := one first pair
    let env := one second pair
    node3 85 amb (node2 tag lex child) (node2 57 lex env)
  matchTag code 34 (finish (field body 3) 33 (field body 2))
    (matchTag code 39 (matchTag body 102 (finish (field body 1) 39 (field body 2)) .zero) .zero)

def thinExecModel (w : Nat) : Nat :=
  let f := inspectWord w
  let code := inspectWord (f 2)
  let body := inspectWord (code 2)
  let old := inspectWord (f 3) 2
  let finish := fun lens tag child =>
    let p := decode (test rawLensPR lens old)
    nodeCode 85 [f 1,nodeCode tag [p.1,child],nodeCode 57 [p.1,p.2]]
  if code 0 = 34 then finish (body 3) 33 (body 2)
  else if code 0 = 39 then
    if body 0 = 102 then finish (body 1) 39 (body 2) else 0
  else 0

theorem thinExecRun (w : Nat) :
    Aperture.Code.unary rawExecThinPR w = thinExecModel w := by
  unfold Aperture.Code.unary rawExecThinPR thinExecModel
  simp only [matchTagRun,node3Exact,node2Exact,fieldRun,runOne,runTwo,runFirst,runSecond,PR.eval]
  rfl

theorem viewStepFromWord {R : Root} {k : Nat} (hk : 1 < k) {C F : Frame}
    (W : ArenaWords R k) (v : View R k F) (g : Env (Code R k) k C F) (old : badRoof (bracket C) = true) :
    (tryStep hk (⟨C,.exec (.view v) g,old⟩ : Cursor R k)).map (fun t => commandWord W t.val.cmd) =
      some (Aperture.Code.unary rawExecThinPR (commandWord W (.exec (.view v) g))) := by
  rw [StockIndexedUnifiedPRModal.actualGo hk W _ (.exec (.authored v.h) (g.pull v.pull)) old rfl,
    thinExecRun]
  simp [thinExecModel,commandWord,codeWord,captureWord,viewWord,inspectNode,lensFromWord W g v.pull,decoded]

theorem readyStepFromWord {R : Root} {k : Nat} (hk : 1 < k) {C F D : Frame}
    (W : ArenaWords R k) (m : ThinMap F D) (t : Full.ITree k D)
    (g : Env (Code R k) k C F) (old : badRoof (bracket C) = true) :
    (tryStep hk (⟨C,.exec (.ready (.thin m t)) g,old⟩ : Cursor R k)).map (fun t => commandWord W t.val.cmd) =
      some (Aperture.Code.unary rawExecThinPR (commandWord W (.exec (.ready (.thin m t)) g))) := by
  rw [StockIndexedUnifiedPRModal.actualGo hk W _ (.exec (.ready t) (g.pull m)) old rfl,thinExecRun]
  simp [thinExecModel,commandWord,codeWord,captureWord,treeWord,inspectNode,lensFromWord W g m,decoded]

#print axioms lensFromWord
#print axioms viewStepFromWord
#print axioms readyStepFromWord
end StockIndexedUnifiedPRRawThin
