import SourceProofTransport.Indexed.StockIndexedSourcePRInferTheory
import SourceProofTransport.Indexed.StockIndexedSourcePRSeqWell
import SourceProofTransport.Indexed.StockIndexedSourcePRLift
import SourceProofTransport.Indexed.StockIndexedSourcePRContext

set_option warningAsError true
set_option autoImplicit false

namespace StockIndexedSourcePRInferQuant
open Aperture.Bridge Aperture.Code Aperture.Batch
open Z3Source
open StockIndexedUnifiedPRScaffold (vec)
open StockIndexedUnifiedPRPaint (pushPR runPush)
open StockIndexedUnifiedPRArithmetic
open StockIndexedUnifiedPRTableAt (three run3 runThree)
open StockIndexedSourcePRScope (srcField fieldRunSource testTag testTagRun packVec)
open StockIndexedSourcePRWell (wfPR wfFromWord)
open StockIndexedSourcePRContext (pushExact)
open StockIndexedSourcePRTermCheck (allowed allowedExact termHasPR termHasExact)
open StockIndexedSourcePRNumTransform (src2 src2Run)
open StockIndexedSourcePRInferTheory (four runFour run4 SubstCode strict seqPR seqRun wordSeq cseq rawAllow rawAllowExact allowRun)
open StockIndexedSourcePREquality (formInj seqInj)
open Aperture.Tier.RigidLazyCompiler.SourceCodes (proof form term node seq decodeNode)

def pick {n : Nat} (w : PR n) : PR n := one first (one pred w)
def suffix {n : Nat} (w : PR n) : PR n := one second (one pred w)

def quantPR (liftSeq : PR 2) (wfSeq : PR 2) (substFm : PR 4) : PR 3 :=
  let p := PR.proj 0
  let c := PR.proj 1
  let child := PR.proj 2
  let s := srcField p 0
  let A := srcField p 1
  let x := srcField p 2
  let pushed := one StockIndexedSourcePRContext.pushPR (pair c s)
  let G := field child 0
  let D := field child 1
  let U := src2 7 s A
  let V := src2 8 s A
  let Z := four substFm A s .zero x
  let t := two liftSeq x s
  let oldG := field x 0
  let oldD := field x 1
  let moreG := field t 0
  let moreD := field t 1
  let guarded := fun r => strict (allowed s c) (strict (two wfPR A pushed) r)
  let witness := fun r => guarded (strict (three termHasPR x s c) (chooseZero child .zero r))
  let eigen := fun r => guarded (strict (two wfSeq x c) (chooseZero child .zero r))
  let allL := witness (chooseZero G .zero
    (eqIf (pick G) Z (seqPR (pushPR U (suffix G)) D) .zero))
  let exR := witness (chooseZero D .zero
    (eqIf (pick D) Z (seqPR G (pushPR V (suffix D))) .zero))
  let allR := eigen (eqIf child (seqPR moreG (pushPR A moreD))
    (seqPR oldG (pushPR U oldD)) .zero)
  let exL := eigen (eqIf child (seqPR (pushPR A moreG) moreD)
    (seqPR (pushPR V oldG) oldD) .zero)
  testTag p 19 allL (testTag p 20 allR (testTag p 21 exR (testTag p 22 exL .zero)))

def Quant : Pf → Prop
  | .allL .. | .allR .. | .exR .. | .exL .. => True
  | _ => False

def childCheck (c : Ctx) : Pf → Option Seq
  | .allL _ _ _ p | .exR _ _ _ p => infer c p
  | .allR s _ _ p | .exL s _ _ p => infer (c.push s) p
  | _ => none

def SeqLiftCode (l : PR 2) : Prop :=
  ∀ (q : Seq) (s : SortTy), test l (seq q) s.level = seq (q.lift s 0)
def SeqWfCode (l : PR 2) : Prop :=
  ∀ (q : Seq) (c : Ctx), test l (seq q) (vec c) = (q.wf c).toNat

def authoredChild (c : Ctx) : Pf → Option (Ctx × Pf)
  | .allL _ _ _ p | .exR _ _ _ p => some (c,p)
  | .allR s _ _ p | .exL s _ _ p => some (c.push s,p)
  | _ => none

theorem sameChild (c : Ctx) (p : Pf) :
    childCheck c p = (authoredChild c p).bind (fun q => infer q.1 q.2) := by cases p <;> rfl

def frontOf (w : Nat) : Nat := (decode (w-1)).1
def tailOf (w : Nat) : Nat := (decode (w-1)).2

theorem pickRun {n : Nat} (w : PR n) (g : Fin n → Nat) : (pick w).eval g = frontOf (w.eval g) := by
  simp [pick,frontOf,runOne,runPred,runFirst]
theorem suffixRun {n : Nat} (w : PR n) (g : Fin n → Nat) : (suffix w).eval g = tailOf (w.eval g) := by
  simp [suffix,tailOf,runOne,runPred,runSecond]

def rawSeq (g d : Nat) : Nat := vec [g,d]
def push (x t : Nat) : Nat := encode x t+1

def model (liftSeq wfSeq : PR 2) (sub : PR 4) (p c child : Nat) : Nat :=
  let d := decode (p-1)
  let f := inspectWord d.2
  let s := f 0
  let A := f 1
  let x := f 2
  let g := inspectWord child 0
  let D := inspectWord child 1
  let yw := run4 sub A s 0 x
  let ts := test liftSeq x s
  let U := node 7 [s,A]
  let V := node 8 [s,A]
  let guard := fun (v : Nat) =>
    if rawAllow s c=1 then
      if test wfPR A (Aperture.Code.unary StockIndexedSourcePRContext.pushPR (encode c s))=1 then v else 0
    else 0
  let witness := fun (v : Nat) => guard (if run3 termHasPR x s c=1 then if child=0 then 0 else v else 0)
  let eigen := fun (v : Nat) => guard (if test wfSeq x c=1 then if child=0 then 0 else v else 0)
  if d.1=19 then witness (if g=0 then 0 else if frontOf g=yw then rawSeq (push U (tailOf g)) D else 0)
  else if d.1=20 then eigen (if child=rawSeq (inspectWord ts 0) (push A (inspectWord ts 1)) then
      rawSeq (inspectWord x 0) (push U (inspectWord x 1)) else 0)
  else if d.1=21 then witness (if D=0 then 0 else if frontOf D=yw then rawSeq g (push V (tailOf D)) else 0)
  else if d.1=22 then eigen (if child=rawSeq (push A (inspectWord ts 0)) (inspectWord ts 1) then
      rawSeq (push V (inspectWord x 0)) (inspectWord x 1) else 0)
  else 0

set_option maxHeartbeats 650000 in
theorem quantRun (l w : PR 2) (sf : PR 4) (p c x : Nat) :
    run3 (quantPR l w sf) p c x=model l w sf p c x := by
  unfold run3 quantPR model strict rawSeq push
  simp only [testTagRun,fieldRunSource,runEq,runInc,runTwo,runOne,runPair,runThree,runFour,
    seqRun,runPush,src2Run,allowRun,fieldRun,pickRun,suffixRun,runChoose,PR.eval,
    StockIndexedSourcePRLift.arg3a,StockIndexedSourcePRLift.arg3b,StockIndexedSourcePRLift.arg3c]

theorem seqRaw (q : Seq) : seq q=rawSeq (vec (q.ant.map form)) (vec (q.suc.map form)) := by
  simp [seq,rawSeq,packVec]

theorem readAnt (q : Seq) : inspectWord (seq q) 0=vec (q.ant.map form) := by
  rw [seqRaw]
  simp [rawSeq,inspectVec]
theorem readSuc (q : Seq) : inspectWord (seq q) 1=vec (q.suc.map form) := by
  rw [seqRaw]
  simp [rawSeq,inspectVec]

theorem seqNZ (q : Seq) : seq q≠0 := by
  rw [seqRaw]; simp [rawSeq,vec]

theorem codeEq (q r : Seq) : seq q=seq r ↔ q=r := seqInj.eq_iff
theorem frmEq (a b : Fm) : form a=form b ↔ a=b := formInj.eq_iff

theorem r0 (a b : Nat) : inspectWord (encode a b+1) 0=a := StockIndexedUnifiedPRTable.pickHead a b
theorem r1 (a b c : Nat) : inspectWord (encode a (encode b c+1)+1) 1=b :=
  (StockIndexedUnifiedPRTable.pickTail a (encode b c+1) 0).trans (r0 _ _)
theorem r2 (a b c d : Nat) : inspectWord (encode a (encode b (encode c d+1)+1)+1) 2=c :=
  (StockIndexedUnifiedPRTable.pickTail a (encode b (encode c d+1)+1) 1).trans (r1 _ _ _)

theorem openVec (a : Fm) (r : List Fm) :
    frontOf (vec ((a::r).map form))=form a ∧ tailOf (vec ((a::r).map form))=vec (r.map form) := by
  simp [frontOf,tailOf,vec,decoded]

set_option maxHeartbeats 800000 in
set_option linter.unusedSimpArgs false in
theorem quantExact (liftSeq wfSeq : PR 2) (sf : PR 4)
    (lift : SeqLiftCode liftSeq) (wf : SeqWfCode wfSeq) (sub : SubstCode sf)
    (c : Ctx) (p : Pf) (h : Quant p) :
    run3 (quantPR liftSeq wfSeq sf) (proof p) (vec c) (wordSeq (childCheck c p)) =
      wordSeq (infer c p) := by
  rw [quantRun]
  unfold SeqLiftCode at lift
  unfold SeqWfCode at wf
  unfold SubstCode at sub
  have aw (s : SortTy) : Aperture.Code.unary StockIndexedSourcePRContext.pushPR (encode (vec c) s.level)=
      vec (c.push s) := pushExact c s.level
  have allow (s : SortTy) : rawAllow s.level (vec c)=1 ↔ c.allows s=true := by
    rw [rawAllowExact]
    cases c.allows s <;> decide
  have wfS (q : Seq) : test wfSeq (seq q) (vec c)=1 ↔ q.wf c=true := by
    rw [wf]
    cases q.wf c <;> decide
  have inh (s : SortTy) (t : Tm) : run3 termHasPR (term t) s.level (vec c)=1 ↔ t.has c s=true := by
    rw [termHasExact]
    cases t.has c s <;> decide
  have addA (q : Seq) (a : Fm) :
      rawSeq (push (form a) (vec (q.ant.map form))) (vec (q.suc.map form)) =
        seq ⟨a :: q.ant, q.suc⟩ := by rw [seqRaw]; rfl
  have addD (q : Seq) (a : Fm) :
      rawSeq (vec (q.ant.map form)) (push (form a) (vec (q.suc.map form))) =
        seq ⟨q.ant, a :: q.suc⟩ := by rw [seqRaw]; rfl
  cases p <;> try contradiction
  case allL s a t b =>
    cases eq : infer c b with
    | none =>
      simp [model,proof,decodeNode,packVec,inspectVec,childCheck,wordSeq,infer,eq]
      all_goals try (split <;> simp_all)
    | some q =>
      rcases q with ⟨G,D⟩
      cases G with
      | nil =>
        simp [model,proof,decodeNode,packVec,inspectVec,childCheck,wordSeq,infer,eq,
          readAnt,readSuc,rawSeq,seq,vec,r0,r1,r2]
      | cons x more =>
        by_cases hs : c.allows s = true <;> by_cases hf : a.wf (c.push s) = true <;>
          by_cases ht : t.has c s = true <;> by_cases hm : x=a.subst s 0 t <;>
          simp [model,proof,decodeNode,packVec,inspectVec,childCheck,wordSeq,infer,
            eq,allow,aw,wfFromWord,inh,sub,readAnt,readSuc,seqNZ,openVec,frmEq,push,rawSeq,seq,vec,r0,r1,r2,
            frontOf,tailOf,decoded,form,hs,hf,ht,hm]
  case exR s a t b =>
    cases eq : infer c b with
    | none =>
      simp [model,proof,decodeNode,packVec,inspectVec,childCheck,wordSeq,infer,eq]
      all_goals try (split <;> simp_all)
    | some q =>
      rcases q with ⟨G,D⟩
      cases D with
      | nil =>
        simp [model,proof,decodeNode,packVec,inspectVec,childCheck,wordSeq,infer,eq,
          readAnt,readSuc,rawSeq,seq,vec,r0,r1,r2]
      | cons x more =>
        by_cases hs : c.allows s = true <;> by_cases hf : a.wf (c.push s) = true <;>
          by_cases ht : t.has c s = true <;> by_cases hm : x=a.subst s 0 t <;>
          simp [model,proof,decodeNode,packVec,inspectVec,childCheck,wordSeq,infer,
            eq,allow,aw,wfFromWord,inh,sub,readAnt,readSuc,seqNZ,openVec,frmEq,push,rawSeq,seq,vec,r0,r1,r2,
            frontOf,tailOf,decoded,form,hs,hf,ht,hm]
  case allR s a q b =>
    cases eq : infer (c.push s) b with
    | none =>
      simp [model,proof,decodeNode,packVec,inspectVec,childCheck,wordSeq,infer,eq]
      all_goals try (split <;> simp_all)
    | some j =>
      by_cases hs : c.allows s = true <;> by_cases hf : a.wf (c.push s)=true <;>
        by_cases hw : q.wf c = true <;>
        by_cases he : j=⟨(q.lift s 0).ant,a::(q.lift s 0).suc⟩ <;>
        simp [model,proof,decodeNode,packVec,inspectVec,childCheck,wordSeq,infer,
          eq,allow,aw,wfFromWord,wfS,lift,readAnt,readSuc,seqNZ,addD,codeEq,hs,hf,hw,he,form]
      all_goals simp [rawSeq,push,seq,vec,packVec,form]
  case exL s a q b =>
    cases eq : infer (c.push s) b with
    | none =>
      simp [model,proof,decodeNode,packVec,inspectVec,childCheck,wordSeq,infer,eq]
      all_goals try (split <;> simp_all)
    | some j =>
      by_cases hs : c.allows s = true <;> by_cases hf : a.wf (c.push s)=true <;>
        by_cases hw : q.wf c = true <;>
        by_cases he : j=⟨a::(q.lift s 0).ant,(q.lift s 0).suc⟩ <;>
        simp [model,proof,decodeNode,packVec,inspectVec,childCheck,wordSeq,infer,
          eq,allow,aw,wfFromWord,wfS,lift,readAnt,readSuc,seqNZ,addA,codeEq,hs,hf,hw,he,form]
      all_goals simp [rawSeq,push,seq,vec,packVec,form]

#print axioms sameChild
#print axioms quantExact
end StockIndexedSourcePRInferQuant
