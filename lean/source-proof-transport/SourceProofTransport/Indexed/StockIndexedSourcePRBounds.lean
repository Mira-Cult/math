import SourceProofTransport.Calculus.GentzenRigidSourceCodes
import SourceProofTransport.Indexed.StockIndexedUnifiedPRRawRoles
import SourceProofTransport.Indexed.StockIndexedUnifiedPRRawPlug

set_option warningAsError true
set_option autoImplicit false

namespace StockIndexedSourcePRBounds
open Aperture.Bridge Aperture.Code Aperture.Batch
open Z3Source
open StockLogicalBase (sourceHeight)
open StockIndexedUnifiedPRScaffold (vec)
open StockIndexedUnifiedPRPaint (pushPR runPush)
open StockIndexedUnifiedPRPaintThin (constant constantExact)
open StockIndexedUnifiedPRArithmetic
open StockIndexedUnifiedPRTable
open StockIndexedUnifiedPRRawRoles (big bigEval)
open Aperture.Tier.RigidLazyCompiler.SourceCodes (node proof decodeNode)
open Aperture.KB (pack)

theorem packVec (xs : List Nat) : pack xs = vec xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change encode x (pack xs)+1 = encode x (vec xs)+1
    rw [ih]

def srcTag {n : Nat} (c : PR n) : PR n := one first (one pred c)
def srcField {n : Nat} (c : PR n) (j : Nat) : PR n := field (one second (one pred c)) j

theorem tagRun {n : Nat} (c : PR n) (args : Fin n → Nat) :
    (srcTag c).eval args = (decode (c.eval args-1)).1 := by rw [srcTag,runOne,runFirst,runOne,runPred]

theorem fieldRunSource {n : Nat} (c : PR n) (j : Nat) (args : Fin n → Nat) :
    (srcField c j).eval args = inspectWord (decode (c.eval args-1)).2 j := by
  rw [srcField,fieldRun,runOne,runSecond,runOne,runPred]

def testTag {n : Nat} (c : PR n) (tag : Nat) (yes no : PR n) : PR n :=
  eqIf (srcTag c) (constant tag) yes no

theorem testTagRun {n : Nat} (c : PR n) (tag : Nat) (yes no : PR n) (args : Fin n → Nat) :
    (testTag c tag yes no).eval args =
      if (decode (c.eval args-1)).1=tag then yes.eval args else no.eval args := by
  rw [testTag,runEq,tagRun,constantExact]

def inTags (tags : List Nat) : PR 1 :=
  match tags with
  | [] => .zero
  | x::t => eqIf (.proj 0) (constant x) (inc .zero) (inTags t)

theorem inTagsRun (tags : List Nat) (x : Nat) :
    Aperture.Code.unary (inTags tags) x = if x ∈ tags then 1 else 0 := by
  induction tags with
  | nil => rfl
  | cons a t ih =>
    unfold Aperture.Code.unary inTags
    rw [runEq,constantExact]
    change (if x=a then 1 else Aperture.Code.unary (inTags t) x) = _
    rw [ih]
    by_cases m : x=a <;> simp [m,List.mem_cons]

def matchGroup {n : Nat} (x : PR n) (tags : List Nat) (yes no : PR n) : PR n :=
  chooseZero (one (inTags tags) x) no yes

theorem matchGroupRun {n : Nat} (x : PR n) (tags : List Nat) (yes no : PR n) (args : Fin n → Nat) :
    (matchGroup x tags yes no).eval args = if x.eval args ∈ tags then yes.eval args else no.eval args := by
  rw [matchGroup,runChoose,runOne,inTagsRun]
  by_cases h : x.eval args ∈ tags <;> simp [h]

def heightStep : PR 2 :=
  let w := PR.proj 0
  let t := PR.proj 1
  let z := srcTag w
  let c := fun i => priorPR w (srcField w i) t
  let a := inc (c 0)
  let b := inc (c 1)
  let d := inc (c 3)
  let x := inc (big (c 1) (c 2))
  let y := inc (big (c 0) (c 1))
  matchGroup z [2,3,6,7,13,14,17,18] b (matchGroup z [4,5,9,10,12] a
    (matchGroup z [19,20,21,22] d (testTag w 8 x (matchGroup z [11,15,16] y (inc .zero)))))

def heightModel (w t : Nat) : Nat :=
  let p := decode (w-1)
  let c := fun i => inspectWord t (w-(inspectWord p.2 i+1))
  if p.1∈[2,3,6,7,13,14,17,18] then c 1+1 else if p.1∈[4,5,9,10,12] then c 0+1
  else if p.1∈[19,20,21,22] then c 3+1 else if p.1=8 then max (c 1) (c 2)+1
  else if p.1∈[11,15,16] then max (c 0) (c 1)+1 else 1

theorem heightRun (w t : Nat) : test heightStep w t = heightModel w t := by
  unfold test heightStep heightModel
  simp only [matchGroupRun,testTagRun,tagRun,runInc,bigEval,priorEval,fieldRunSource,PR.eval]
  rfl

def HRel (w r : Nat) : Prop := ∀ p : Pf, proof p=w → r=sourceHeight p

set_option linter.unusedSimpArgs false in
theorem heightLocal (w t : Nat) (sub : OnTable HRel w t) : HRel w (test heightStep w t) := by
  intro p same
  subst w
  rw [heightRun]
  have below (tag : Nat) (xs : List Nat) (q : Pf)
      (parent : proof p=node tag xs) (child : proof q ∈ xs) := by
    have lt : proof q < proof p := by rw [parent]; exact Aperture.Tier.RigidLazyCompiler.SourceCodes.nodeArgSmaller child
    simpa only [parent] using sub _ lt q rfl
  cases p
  case wkL x p =>
    have h := below 2 [_,proof p] p rfl (by simp)
    simp [heightModel,proof,decodeNode,packVec,inspectVec,sourceHeight,h]
  case wkR x p =>
    have h := below 3 [_,proof p] p rfl (by simp)
    simp [heightModel,proof,decodeNode,packVec,inspectVec,sourceHeight,h]
  case unfocusL x p =>
    have h := below 6 [_,proof p] p rfl (by simp)
    simp [heightModel,proof,decodeNode,packVec,inspectVec,sourceHeight,h]
  case unfocusR x p =>
    have h := below 7 [_,proof p] p rfl (by simp)
    simp [heightModel,proof,decodeNode,packVec,inspectVec,sourceHeight,h]
  case andL1 x p =>
    have h := below 13 [_,proof p] p rfl (by simp)
    simp [heightModel,proof,decodeNode,packVec,inspectVec,sourceHeight,h]
  case andL2 x p =>
    have h := below 14 [_,proof p] p rfl (by simp)
    simp [heightModel,proof,decodeNode,packVec,inspectVec,sourceHeight,h]
  case orR1 x p =>
    have h := below 17 [_,proof p] p rfl (by simp)
    simp [heightModel,proof,decodeNode,packVec,inspectVec,sourceHeight,h]
  case orR2 x p =>
    have h := below 18 [_,proof p] p rfl (by simp)
    simp [heightModel,proof,decodeNode,packVec,inspectVec,sourceHeight,h]
  case ctrL p =>
    have h := below 4 [proof p] p rfl (by simp)
    simp [heightModel,proof,decodeNode,packVec,inspectVec,sourceHeight,h]
  case ctrR p =>
    have h := below 5 [proof p] p rfl (by simp)
    simp [heightModel,proof,decodeNode,packVec,inspectVec,sourceHeight,h]
  case negL p =>
    have h := below 9 [proof p] p rfl (by simp)
    simp [heightModel,proof,decodeNode,packVec,inspectVec,sourceHeight,h]
  case negR p =>
    have h := below 10 [proof p] p rfl (by simp)
    simp [heightModel,proof,decodeNode,packVec,inspectVec,sourceHeight,h]
  case impR p =>
    have h := below 12 [proof p] p rfl (by simp)
    simp [heightModel,proof,decodeNode,packVec,inspectVec,sourceHeight,h]
  case allL s a q p =>
    have h := below 19 [_,_,_,proof p] p rfl (by simp)
    simp [heightModel,proof,decodeNode,packVec,inspectVec,sourceHeight,h]
  case allR s a q p =>
    have h := below 20 [_,_,_,proof p] p rfl (by simp)
    simp [heightModel,proof,decodeNode,packVec,inspectVec,sourceHeight,h]
  case exR s a q p =>
    have h := below 21 [_,_,_,proof p] p rfl (by simp)
    simp [heightModel,proof,decodeNode,packVec,inspectVec,sourceHeight,h]
  case exL s a q p =>
    have h := below 22 [_,_,_,proof p] p rfl (by simp)
    simp [heightModel,proof,decodeNode,packVec,inspectVec,sourceHeight,h]
  case cut a l r =>
    have h := below 8 [_,proof l,proof r] l rfl (by simp)
    have g := below 8 [_,proof l,proof r] r rfl (by simp)
    simp [heightModel,proof,decodeNode,packVec,inspectVec,sourceHeight,h,g]
  case impL l r =>
    have h := below 11 [proof l,proof r] l rfl (by simp)
    have g := below 11 [proof l,proof r] r rfl (by simp)
    simp [heightModel,proof,decodeNode,packVec,inspectVec,sourceHeight,h,g]
  case andR l r =>
    have h := below 15 [proof l,proof r] l rfl (by simp)
    have g := below 15 [proof l,proof r] r rfl (by simp)
    simp [heightModel,proof,decodeNode,packVec,inspectVec,sourceHeight,h,g]
  case orL l r =>
    have h := below 16 [proof l,proof r] l rfl (by simp)
    have g := below 16 [proof l,proof r] r rfl (by simp)
    simp [heightModel,proof,decodeNode,packVec,inspectVec,sourceHeight,h,g]
  all_goals simp [heightModel,proof,decodeNode,packVec,inspectVec,sourceHeight]

def heightPR : PR 1 := appendPR heightStep

theorem heightFromWord (p : Pf) : Aperture.Code.unary heightPR (proof p)=sourceHeight p :=
  courseCorrect heightStep HRel heightLocal _ p rfl

def rootFuelPR : PR 1 := one heightPR (field (.proj 0) 1)

theorem rootFuelExact (R : StockTheoryLeafEnvelope.Root) :
    Aperture.Code.unary rootFuelPR (Aperture.Tier.RigidLazyCompiler.SourceCodes.root R) =
      sourceHeight R.original := by
  unfold Aperture.Code.unary rootFuelPR
  rw [runOne,fieldRun]
  change Aperture.Code.unary heightPR (inspectWord (Aperture.Tier.RigidLazyCompiler.SourceCodes.root R) 1) = _
  have e : inspectWord (Aperture.Tier.RigidLazyCompiler.SourceCodes.root R) 1=proof R.original := by
    simp [Aperture.Tier.RigidLazyCompiler.SourceCodes.root,packVec,inspectVec]
  rw [e]
  exact heightFromWord R.original

#print axioms heightFromWord
#print axioms rootFuelExact
end StockIndexedSourcePRBounds
