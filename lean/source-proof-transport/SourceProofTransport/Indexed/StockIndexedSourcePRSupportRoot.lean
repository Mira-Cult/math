import SourceProofTransport.Indexed.StockIndexedSourcePRSupportFormula
import SourceProofTransport.Indexed.StockIndexedUnifiedPRRawRoles

set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
namespace StockIndexedSourcePRSupportRoot
open Aperture.Code Aperture.Bridge
open Z3Source
open StockTheoryLeafEnvelope (Root)
open Aperture.Tier.RigidLazyCompiler.SourceCodes (proof form term seq root nodeArgSmaller decodeNode)
open StockIndexedSourcePRBounds (srcTag srcField tagRun fieldRunSource matchGroup matchGroupRun packVec)
open StockIndexedUnifiedPRScaffold (vec)
open StockIndexedUnifiedPRArithmetic
open StockIndexedUnifiedPRPaintThin (constant constantExact)
open StockIndexedUnifiedPRTable (OnTable courseCorrect priorPR priorEval appendPR)
open StockIndexedUnifiedPRRawRoles (repeatPR repeatExact)
open StockIndexedUnifiedPRPaint (pushPR runPush)
open StockIndexedSourcePRSupportFormula (maxN maxRun termSlots termExact formulaSlots formulaExact seqSlots seqExact arg2a arg2b)

def proofStep : PR 2 :=
  let w := PR.proj 0
  let t := PR.proj 1
  let f := srcField w
  let c := fun i => priorPR w (f i) t
  let x := fun i => one formulaSlots (f i)
  let u := fun i => termSlots (f i)
  let ord := inc (f 0)
  let e := srcTag w
  matchGroup e [0] (x 0) <|
  matchGroup e [2,3,13,14,17,18] (maxN (x 0) (c 1)) <|
  matchGroup e [4,5,9,10,12] (c 0) <|
  matchGroup e [6,7] (c 1) <|
  matchGroup e [8] (maxN (x 0) (maxN (c 1) (c 2))) <|
  matchGroup e [11,15,16] (maxN (c 0) (c 1)) <|
  matchGroup e [19,21] (maxN ord (maxN (x 1) (maxN (u 2) (c 3)))) <|
  matchGroup e [20,22] (maxN ord (maxN (x 1) (maxN (seqSlots (f 2)) (c 3)))) <|
  matchGroup e [23] (maxN (inc ord) (x 1)) <|
  matchGroup e [24] (inc ord) <|
  matchGroup e [25] (maxN (inc .zero) (x 0)) <|
  matchGroup e [26] (maxN ord (u 1)) <|
  matchGroup e [27] (maxN ord (maxN (u 1) (maxN (u 2) (x 3)))) <|
  matchGroup e [28] (inc .zero) .zero

def proofSlots : PR 1 := appendPR proofStep
def Own (w out : Nat) : Prop := ∀ p : Pf, proof p=w → out=Support.proof p

/-! Actual source support rows. The recursive arguments and numeric fields
are explicit; each prior-table lookup is still checked at the original
strictly smaller proof code. -/
local macro "verifySupportOne " old:ident p:ident tag:num " [" args:term,* "]" : tactic =>
  `(tactic| (
    have h0 := $old (proof $p) (nodeArgSmaller (tag:=$tag) (args:=[$args,*]) (by simp)) $p rfl
    simp only [proof] at h0
    simp [test,proofStep,matchGroupRun,tagRun,fieldRunSource,priorEval,decodeNode,packVec,inspectVec,
      PR.eval,arg2a,arg2b,maxRun,runOne,runInc,formulaExact,proof,Support.proof,Support.slots,h0]))

local macro "verifySupportTwo " old:ident l:ident r:ident tag:num " [" args:term,* "]" : tactic =>
  `(tactic| (
    have h0 := $old (proof $l) (nodeArgSmaller (tag:=$tag) (args:=[$args,*]) (by simp)) $l rfl
    have h1 := $old (proof $r) (nodeArgSmaller (tag:=$tag) (args:=[$args,*]) (by simp)) $r rfl
    simp only [proof] at h0 h1
    simp [test,proofStep,matchGroupRun,tagRun,fieldRunSource,priorEval,decodeNode,packVec,inspectVec,
      PR.eval,arg2a,arg2b,maxRun,runOne,runInc,formulaExact,proof,Support.proof,Support.slots,h0,h1]))

local macro "verifySupportQuant " old:ident z:ident p:ident tag:num " [" args:term,* "]"
    source:term:max payload:ident code:ident exactLemma:ident : tactic =>
  `(tactic| (
    have h0 := $old (proof $p) (nodeArgSmaller (tag:=$tag) (args:=[$args,*]) (by simp)) $p rfl
    let g := cons (proof $source) (cons $z Fin.elim0)
    have a0 : (srcField (.proj 0) 2 : PR 2).eval g=$code $payload := by
      simp [g,fieldRunSource,proof,decodeNode,packVec,inspectVec,PR.eval,arg2a,arg2b]
    have aux0 := $exactLemma (srcField (.proj 0) 2) g $payload a0
    simp only [proof] at h0
    simp only [g,proof] at aux0
    change proofStep.eval g=_
    simp [g,proofStep,matchGroupRun,tagRun,fieldRunSource,priorEval,decodeNode,packVec,inspectVec,
      PR.eval,arg2a,arg2b,maxRun,runOne,runInc,formulaExact,proof,Support.proof,Support.slots,h0,aux0]))

/-- The actual finite sort support counts every formula/operand and
side sequent authored by the 29 constructors, not just the conclusion
or a support inferred from already compiled runtime data. -/
theorem proofLocal (w z : Nat) (old : OnTable Own w z) : Own w (test proofStep w z) := by
  intro p e
  subst w
  cases p
  case wkL a p =>
    verifySupportOne old p 2 [form a,proof p]
  case wkR a p =>
    verifySupportOne old p 3 [form a,proof p]
  case ctrL p =>
    verifySupportOne old p 4 [proof p]
  case ctrR p =>
    verifySupportOne old p 5 [proof p]
  case unfocusL i p =>
    verifySupportOne old p 6 [i,proof p]
  case unfocusR i p =>
    verifySupportOne old p 7 [i,proof p]
  case cut a l r =>
    verifySupportTwo old l r 8 [form a,proof l,proof r]
  case negL p =>
    verifySupportOne old p 9 [proof p]
  case negR p =>
    verifySupportOne old p 10 [proof p]
  case impL l r =>
    verifySupportTwo old l r 11 [proof l,proof r]
  case impR p =>
    verifySupportOne old p 12 [proof p]
  case andL1 a p =>
    verifySupportOne old p 13 [form a,proof p]
  case andL2 a p =>
    verifySupportOne old p 14 [form a,proof p]
  case andR l r =>
    verifySupportTwo old l r 15 [proof l,proof r]
  case orL l r =>
    verifySupportTwo old l r 16 [proof l,proof r]
  case orR1 a p =>
    verifySupportOne old p 17 [form a,proof p]
  case orR2 a p =>
    verifySupportOne old p 18 [form a,proof p]
  case allL s a x p =>
    verifySupportQuant old z p 19 [s.level,form a,term x,proof p] (.allL s a x p) x term termExact
  case allR s a q p =>
    verifySupportQuant old z p 20 [s.level,form a,seq q,proof p] (.allR s a q p) q seq seqExact
  case exR s a x p =>
    verifySupportQuant old z p 21 [s.level,form a,term x,proof p] (.exR s a x p) x term termExact
  case exL s a q p =>
    verifySupportQuant old z p 22 [s.level,form a,seq q,proof p] (.exL s a q p) q seq seqExact
  case eqRefl s x =>
    let g := cons (proof (.eqRefl s x)) (cons z Fin.elim0)
    have a0 : (srcField (.proj 0) 1 : PR 2).eval g=term x := by
      simp [g,fieldRunSource,proof,decodeNode,packVec,inspectVec,PR.eval,arg2a,arg2b]
    have aux0 := termExact (srcField (.proj 0) 1) g x a0
    simp only [g,proof] at aux0
    change proofStep.eval g=_
    simp [g,proofStep,matchGroupRun,tagRun,fieldRunSource,priorEval,decodeNode,packVec,inspectVec,
      PR.eval,arg2a,arg2b,maxRun,runOne,runInc,formulaExact,proof,Support.proof,Support.slots,aux0]
  case eqSubst s x y a =>
    let g := cons (proof (.eqSubst s x y a)) (cons z Fin.elim0)
    have a0 : (srcField (.proj 0) 1 : PR 2).eval g=term x := by
      simp [g,fieldRunSource,proof,decodeNode,packVec,inspectVec,PR.eval,arg2a,arg2b]
    have aux0 := termExact (srcField (.proj 0) 1) g x a0
    have a1 : (srcField (.proj 0) 2 : PR 2).eval g=term y := by
      simp [g,fieldRunSource,proof,decodeNode,packVec,inspectVec,PR.eval,arg2a,arg2b]
    have aux1 := termExact (srcField (.proj 0) 2) g y a1
    simp only [g,proof] at aux0 aux1
    change proofStep.eval g=_
    simp [g,proofStep,matchGroupRun,tagRun,fieldRunSource,priorEval,decodeNode,packVec,inspectVec,
      PR.eval,arg2a,arg2b,maxRun,runOne,runInc,formulaExact,proof,Support.proof,Support.slots,aux0,aux1]
  all_goals simp [test,proofStep,matchGroupRun,tagRun,fieldRunSource,decodeNode,packVec,inspectVec,
    PR.eval,arg2a,arg2b,maxRun,runOne,runInc,formulaExact,proof,Support.proof,Support.slots,SortTy.level]

theorem proofExact (p : Pf) :
    Aperture.Code.unary proofSlots (proof p)=Support.proof p :=
  courseCorrect proofStep Own proofLocal _ p rfl

def levelPR : PR 1 := maxN (constant 3) (one proofSlots (.proj 0))

theorem levelExact (p : Pf) : Aperture.Code.unary levelPR (proof p)=Support.level p := by
  unfold Aperture.Code.unary levelPR
  rw [maxRun,constantExact,runOne]
  exact congrArg (max 3) (proofExact p)

theorem arg1 (p : Nat) : cons p Fin.elim0 (0 : Fin 1)=p := rfl

def supportRoot : PR 1 :=
  let word := PR.proj 0
  let levels := one levelPR word
  pushPR (two repeatPR levels .zero) (pushPR word .zero)

theorem exactSupportRoot (p : Pf) :
    Aperture.Code.unary supportRoot (proof p)=root (⟨Ctx.empty (Support.level p),p⟩ : Root) := by
  unfold Aperture.Code.unary supportRoot
  simp [runPush,runTwo,runOne,levelExact,repeatExact,PR.eval,arg1,root,Ctx.empty,packVec,vec]

#print axioms proofExact
#print axioms exactSupportRoot
end StockIndexedSourcePRSupportRoot
