import SourceProofTransport.Indexed.StockIndexedSourcePRWell
import SourceProofTransport.Indexed.StockIndexedSourcePREquality
import SourceProofTransport.Indexed.StockIndexedSourcePRInsert
import SourceProofTransport.Indexed.StockIndexedSourcePRCut
import SourceProofTransport.Indexed.StockIndexedSourcePRSubst

set_option warningAsError true
set_option autoImplicit false

namespace StockIndexedSourcePRInferLocal
open Aperture.Bridge Aperture.Code Aperture.Batch
open Z3Source
open StockIndexedUnifiedPRScaffold (vec)
open StockIndexedUnifiedPRPaint (pushPR runPush)
open StockIndexedUnifiedPRPaintThin (constant constantExact)
open StockIndexedUnifiedPRArithmetic
open StockIndexedUnifiedPRTable
open StockIndexedUnifiedPRTableAt
open StockIndexedSourcePRScope (srcTag srcField tagRun fieldRunSource testTag testTagRun packVec)
open StockIndexedSourcePRWell (wfPR wfFromWord)
open StockIndexedSourcePREquality (formInj listFormInj)
open Aperture.Tier.RigidLazyCompiler.SourceCodes (node proof form seq decodeNode)
open StockIndexedSourcePRCut (seqAnt seqSuc seqNonzero codedContexts)

def wordSeq : Option Seq → Nat
  | none => 0
  | some q => seq q

def seqPR {n : Nat} (a b : PR n) : PR n := pushPR a (pushPR b .zero)
def fCons {n : Nat} (tag : Nat) (xs : PR n) : PR n :=
  inc (pair (constant tag) xs)

def sourceUnary {n : Nat} (tag : Nat) (a : PR n) : PR n := fCons tag (pushPR a .zero)
def sourceBinary {n : Nat} (tag : Nat) (a b : PR n) : PR n := fCons tag (seqPR a b)

def head {n : Nat} (w : PR n) : PR n := one first (one pred w)
def tail {n : Nat} (w : PR n) : PR n := one second (one pred w)

theorem seqRun {n : Nat} (a b : PR n) (args : Fin n → Nat) :
    (seqPR a b).eval args = vec [a.eval args,b.eval args] := by
  rw [seqPR,runPush,runPush]; rfl

theorem sourceUnaryRun {n : Nat} (tag : Nat) (a : PR n) (args : Fin n → Nat) :
    (sourceUnary tag a).eval args = node tag [a.eval args] := by
  rw [sourceUnary,fCons,runInc,runPair,constantExact,runPush]
  simp [node,packVec,vec,PR.eval]

theorem sourceBinaryRun {n : Nat} (tag : Nat) (a b : PR n) (args : Fin n → Nat) :
    (sourceBinary tag a b).eval args = node tag [a.eval args,b.eval args] := by
  rw [sourceBinary,fCons,runInc,runPair,constantExact,seqRun]
  simp [node,packVec]

theorem headRun {n : Nat} (w : PR n) (args : Fin n → Nat) :
    (head w).eval args = (decode (w.eval args-1)).1 := by rw [head,runOne,runFirst,runOne,runPred]

theorem tailRun {n : Nat} (w : PR n) (args : Fin n → Nat) :
    (tail w).eval args = (decode (w.eval args-1)).2 := by rw [tail,runOne,runSecond,runOne,runPred]

def orRefuse {n : Nat} (q out : PR n) : PR n := chooseZero q .zero out

def wfGuard {n : Nat} (ctx f output : PR n) : PR n :=
  eqIf (two wfPR f ctx) (inc .zero) output .zero

def run4 (p : PR 4) (a b c d : Nat) :=
  p.eval (cons a (cons b (cons c (cons d Fin.elim0))))

def localPR : PR 4 :=
  let code := PR.proj 0
  let ctx := PR.proj 1
  let L := PR.proj 2
  let R := PR.proj 3
  let a := srcField code 0
  let G := field L 0
  let D := field L 1
  let H := field R 0
  let E := field R 1
  let g := head G
  let d := head D
  let h := head H
  let e := head E
  let gp := tail G
  let dp := tail D
  let hp := tail H
  let ep := tail E
  let push := pushPR
  let readL := fun body => orRefuse L body
  let readR := fun body => orRefuse R body
  let pass := fun b => wfGuard ctx a b
  let dup := fun w ctx => orRefuse w
    (orRefuse (tail w) (eqIf (head w) (head (tail w)) (ctx (push (head w) (tail (tail w)))) .zero))
  let cutBody := StockIndexedSourcePRSubst.four StockIndexedSourcePRCut.localPR (pass (inc .zero)) a L R
  let lf := two StockIndexedSourcePRInsert.insertPR (pair gp a) g
  let rt := two StockIndexedSourcePRInsert.insertPR (pair dp a) d
  let unfL := readL (orRefuse G (orRefuse lf (seqPR (one pred lf) D)))
  let unfR := readL (orRefuse D (orRefuse rt (seqPR G (one pred rt))))
  let impL := readL (readR (orRefuse D (orRefuse H
    (eqIf G hp (eqIf dp E (seqPR (push (sourceBinary 4 d h) hp) dp) .zero) .zero))))
  let andR := readL (readR (orRefuse D (orRefuse E
    (eqIf G H (eqIf dp ep (seqPR G (push (sourceBinary 5 d e) dp)) .zero) .zero))))
  let orL := readL (readR (orRefuse G (orRefuse H
    (eqIf gp hp (eqIf D E (seqPR (push (sourceBinary 6 g h) gp) D) .zero) .zero))))
  let idCase := pass (seqPR (push a .zero) (push a .zero))
  let botCase := seqPR (push (constant (form .bot)) .zero) .zero
  testTag code 0 idCase
    (testTag code 1 botCase
    (testTag code 2 (pass (readL (seqPR (push a G) D)))
    (testTag code 3 (pass (readL (seqPR G (push a D))))
    (testTag code 4 (readL (dup G (fun gp => seqPR gp D)))
    (testTag code 5 (readL (dup D (fun dp => seqPR G dp)))
    (testTag code 6 unfL (testTag code 7 unfR (testTag code 8 cutBody
    (testTag code 9 (readL (orRefuse D (seqPR (push (sourceUnary 3 d) G) dp)))
    (testTag code 10 (readL (orRefuse G (seqPR gp (push (sourceUnary 3 g) D))))
    (testTag code 11 impL
    (testTag code 12 (readL (orRefuse G (orRefuse D (seqPR gp (push (sourceBinary 4 g d) dp)))))
    (testTag code 13 (pass (readL (orRefuse G (seqPR (push (sourceBinary 5 g a) gp) D))))
    (testTag code 14 (pass (readL (orRefuse G (seqPR (push (sourceBinary 5 a g) gp) D))))
    (testTag code 15 andR
    (testTag code 16 orL
    (testTag code 17 (pass (readL (orRefuse D (seqPR G (push (sourceBinary 6 d a) dp)))))
    (testTag code 18 (pass (readL (orRefuse D (seqPR G (push (sourceBinary 6 a d) dp))))) .zero))))))))))))))))))

/-- Local compiler emits ordinary canonical sequents; rejection has its own word. -/
def run (p : Pf) (c : Ctx) (L R : Option Seq) : Nat :=
  run4 localPR (proof p) (vec c) (wordSeq L) (wordSeq R)

def packedSeq (l r : Nat) := vec [l,r]
def wordCons (x rest : Nat) := encode x rest+1
def refuse (w answer : Nat) := if w=0 then 0 else answer
def wfGate (x c y : Nat) := if test wfPR x c=1 then y else 0

def model (w c L R : Nat) : Nat :=
  let d := decode (w-1)
  let a := inspectWord d.2 0
  let G := inspectWord L 0
  let D := inspectWord L 1
  let H := inspectWord R 0
  let E := inspectWord R 1
  let g := (decode (G-1)).1
  let b := (decode (D-1)).1
  let h := (decode (H-1)).1
  let e := (decode (E-1)).1
  let gp := (decode (G-1)).2
  let dp := (decode (D-1)).2
  let hp := (decode (H-1)).2
  let ep := (decode (E-1)).2
  let dup := fun w next => refuse w (refuse (decode (w-1)).2
    (if (decode (w-1)).1=(decode ((decode (w-1)).2-1)).1 then
      next (wordCons (decode (w-1)).1 (decode ((decode (w-1)).2-1)).2) else 0))
  let lf := test StockIndexedSourcePRInsert.insertPR (encode gp a) g
  let rt := test StockIndexedSourcePRInsert.insertPR (encode dp a) b
  let imp := refuse L (refuse R (refuse D (refuse H
    (if G=hp then if dp=E then packedSeq (wordCons (node 4 [b,h]) hp) dp else 0 else 0))))
  let andBody := refuse L (refuse R (refuse D (refuse E
    (if G=H then if dp=ep then packedSeq G (wordCons (node 5 [b,e]) dp) else 0 else 0))))
  let orBody := refuse L (refuse R (refuse G (refuse H
    (if gp=hp then if D=E then packedSeq (wordCons (node 6 [g,h]) gp) D else 0 else 0))))
  if d.1=0 then wfGate a c (packedSeq (wordCons a 0) (wordCons a 0)) else
  if d.1=1 then packedSeq (wordCons (form .bot) 0) 0 else
  if d.1=2 then wfGate a c (refuse L (packedSeq (wordCons a G) D)) else
  if d.1=3 then wfGate a c (refuse L (packedSeq G (wordCons a D))) else
  if d.1=4 then refuse L (dup G (fun x => packedSeq x D)) else
  if d.1=5 then refuse L (dup D (fun x => packedSeq G x)) else
  if d.1=6 then refuse L (refuse G (refuse lf (packedSeq (lf-1) D))) else
  if d.1=7 then refuse L (refuse D (refuse rt (packedSeq G (rt-1)))) else
  if d.1=8 then StockIndexedSourcePRCut.run4 StockIndexedSourcePRCut.localPR (wfGate a c 1) a L R else
  if d.1=9 then refuse L (refuse D (packedSeq (wordCons (node 3 [b]) G) dp)) else
  if d.1=10 then refuse L (refuse G (packedSeq gp (wordCons (node 3 [g]) D))) else
  if d.1=11 then imp else
  if d.1=12 then refuse L (refuse G (refuse D (packedSeq gp (wordCons (node 4 [g,b]) dp)))) else
  if d.1=13 then wfGate a c (refuse L (refuse G (packedSeq (wordCons (node 5 [g,a]) gp) D))) else
  if d.1=14 then wfGate a c (refuse L (refuse G (packedSeq (wordCons (node 5 [a,g]) gp) D))) else
  if d.1=15 then andBody else
  if d.1=16 then orBody else
  if d.1=17 then wfGate a c (refuse L (refuse D (packedSeq G (wordCons (node 6 [b,a]) dp)))) else
  if d.1=18 then wfGate a c (refuse L (refuse D (packedSeq G (wordCons (node 6 [a,b]) dp)))) else 0

theorem localRun (w c L R : Nat) : run4 localPR w c L R=model w c L R := by
  unfold run4 localPR model wfGuard packedSeq wfGate wordCons orRefuse refuse
  simp only [testTagRun,fieldRunSource,runEq,runChoose,runInc,runTwo,runOne,runPred,runPair,
    StockIndexedSourcePRSubst.runFour,seqRun,runPush,fieldRun,headRun,tailRun,sourceUnaryRun,sourceBinaryRun,
    constantExact,PR.eval]
  rfl

theorem nonzero (q : Seq) : wordSeq (some q) ≠ 0 := seqNonzero q

def Plain : Pf → Prop
  | .allL .. | .allR .. | .exR .. | .exL .. | .comp .. | .ind .. | .ext .. | .pa .. | .eqRefl .. | .eqSubst .. => False
  | _ => True

def premise (p : Pf) : (Option Pf × Option Pf) :=
  match p with
  | .wkL _ p | .wkR _ p | .ctrL p | .ctrR p | .unfocusL _ p | .unfocusR _ p | .negL p | .negR p | .impR p
  | .andL1 _ p | .andL2 _ p | .orR1 _ p | .orR2 _ p => (some p,none)
  | .cut _ p q | .impL p q | .andR p q | .orL p q => (some p,some q)
  | _ => (none,none)

theorem inserted (k : Nat) (a : Fm) (s : List Fm) :
    test StockIndexedSourcePRInsert.insertPR (encode (vec (s.map form)) k) (form a) =
      match Z3Source.insertAt? k a s with
      | none => 0
      | some q => vec (q.map form)+1 := by
  rw [StockIndexedSourcePRInsert.vectorExact,StockIndexedSourcePRInsert.mapInsert]
  cases Z3Source.insertAt? k a s <;> rfl

theorem packedExact (a b : List Fm) :
    packedSeq (vec (a.map form)) (vec (b.map form))=seq ⟨a,b⟩ := by simp [packedSeq,seq,packVec]

theorem rawVecRead0 (a b : Nat) : inspectWord (encode a b+1) 0=a := pickHead a b
theorem rawVecRead1 (a b c : Nat) : inspectWord (encode a (encode b c+1)+1) 1=b :=
  (pickTail a (encode b c+1) 0).trans (pickHead b c)

/-! Local exact numeric-inference row plans. A rule states its actual
premise and which side(s) of the inferred sequent it inspects. The common
verification still checks the explicit numerical model and every branch. -/
local macro "finishPlainOrdinary" : tactic =>
  `(tactic| (all_goals first | rfl | (split <;> simp_all [wordSeq,seq,packVec,vec,form]) | simp [form]))

local macro "finishPlainFocus" : tactic =>
  `(tactic| (
    all_goals try (split <;> simp_all [wordSeq,seq,packVec,vec,form])
    all_goals try (split <;> simp_all [wordSeq,seq,packVec,vec,StockIndexedSourcePRInsert.Word])))

local macro "finishPlainInjection" : tactic =>
  `(tactic| (all_goals try (split <;> simp_all [wordSeq,seq,packVec,vec,form])))

local macro "verifyPlainOne " c:ident p:ident G:ident D:ident " inspect " split:tactic " close " finish:tactic : tactic =>
  `(tactic| (
    cases ch : infer $c:ident $p:ident with
    | none => simp [model,proof,decodeNode,packVec,inspectVec,premise,wordSeq,infer,ch,wfGate,wfFromWord,refuse]
    | some q =>
      rcases q with ⟨$G:ident,$D:ident⟩
      $split:tactic
      all_goals
        simp [model,proof,decodeNode,packVec,inspectVec,premise,wordSeq,infer,ch,wfGate,wfFromWord,refuse,
          seqAnt,seqSuc,seqNonzero,packedSeq,wordCons,form,decoded,codedContexts,formInj.eq_iff,inserted,seq,vec,rawVecRead0,rawVecRead1]
      $finish:tactic))

local macro "verifyPlainPair " c:ident p:ident q:ident G:ident D:ident H:ident E:ident x:ident y:ident : tactic =>
  `(tactic| (
    cases ch : infer $c:ident $p:ident <;> cases ch' : infer $c:ident $q:ident
    all_goals try simp [model,proof,decodeNode,packVec,inspectVec,premise,wordSeq,infer,ch,ch',refuse,seqNonzero]
    rename_i l r
    rcases l with ⟨$G:ident,$D:ident⟩
    rcases r with ⟨$H:ident,$E:ident⟩
    cases $x:ident <;> cases $y:ident <;>
      simp [model,proof,decodeNode,packVec,inspectVec,premise,wordSeq,infer,ch,ch',refuse,seqNonzero,seqAnt,seqSuc,
        packedSeq,wordCons,form,decoded,codedContexts,seq,vec,rawVecRead0,rawVecRead1]
    all_goals first | rfl | (split <;> simp_all [wordSeq,seq,packVec,vec,form]) | simp [form]
    all_goals split <;> simp_all [form,vec]))

set_option maxHeartbeats 2000000 in
set_option linter.unusedSimpArgs false in
theorem plainExact (c : Ctx) (p : Pf) (admit : Plain p) :
    run4 localPR (proof p) (vec c) (wordSeq ((premise p).1.bind (infer c)))
      (wordSeq ((premise p).2.bind (infer c))) = wordSeq (infer c p) := by
  rw [localRun]
  cases p <;> try contradiction
  case cut a l r =>
    have h := StockIndexedSourcePRCut.exactSourceCut c a l r
    simpa [model,proof,decodeNode,packVec,inspectVec,premise,Option.bind,wfGate,wordSeq,
      StockIndexedSourcePRCut.readSeq] using! h
  case id a =>
    by_cases h : a.wf c=true <;>
      simp [model,proof,decodeNode,packVec,inspectVec,premise,wordSeq,infer,h,wfGate,wfFromWord,
        packedSeq,wordCons,seq,vec,rawVecRead0,rawVecRead1]
  case botL => rfl
  case wkL a p =>
    verifyPlainOne c p G D inspect skip close finishPlainOrdinary
  case wkR a p =>
    verifyPlainOne c p G D inspect skip close finishPlainOrdinary
  case ctrL p =>
    cases ch : infer c p with
    | none => simp [model,proof,decodeNode,packVec,inspectVec,premise,wordSeq,infer,ch,wfGate,wfFromWord,refuse]
    | some q =>
      rcases q with ⟨G,D⟩
      cases G
      case' cons x tail => cases tail

      all_goals
        simp [model,proof,decodeNode,packVec,inspectVec,premise,wordSeq,infer,ch,wfGate,wfFromWord,refuse,
          seqAnt,seqSuc,seqNonzero,packedSeq,wordCons,form,decoded,codedContexts,formInj.eq_iff,inserted,seq,vec,rawVecRead0,rawVecRead1]
      all_goals first | rfl | (split <;> simp_all [wordSeq,seq,packVec,vec,form]) | simp [form]
  case ctrR p =>
    cases ch : infer c p with
    | none => simp [model,proof,decodeNode,packVec,inspectVec,premise,wordSeq,infer,ch,wfGate,wfFromWord,refuse]
    | some q =>
      rcases q with ⟨G,D⟩
      cases D
      case' cons x tail => cases tail

      all_goals
        simp [model,proof,decodeNode,packVec,inspectVec,premise,wordSeq,infer,ch,wfGate,wfFromWord,refuse,
          seqAnt,seqSuc,seqNonzero,packedSeq,wordCons,form,decoded,codedContexts,formInj.eq_iff,inserted,seq,vec,rawVecRead0,rawVecRead1]
      all_goals first | rfl | (split <;> simp_all [wordSeq,seq,packVec,vec,form]) | simp [form]
  case unfocusL k p =>
    verifyPlainOne c p G D inspect (cases G) close finishPlainFocus
  case unfocusR k p =>
    verifyPlainOne c p G D inspect (cases D) close finishPlainFocus
  case negL p =>
    verifyPlainOne c p G D inspect (cases D) close finishPlainOrdinary
  case negR p =>
    verifyPlainOne c p G D inspect (cases G) close finishPlainOrdinary
  case impR p =>
    verifyPlainOne c p G D inspect (cases G; all_goals cases D) close finishPlainOrdinary
  case andL1 a p =>
    verifyPlainOne c p G D inspect (cases G) close finishPlainOrdinary
  case andL2 a p =>
    verifyPlainOne c p G D inspect (cases G) close finishPlainOrdinary
  case orR1 a p =>
    verifyPlainOne c p G D inspect (cases D) close finishPlainOrdinary
  case orR2 a p =>
    verifyPlainOne c p G D inspect (cases D) close finishPlainInjection
  case impL p q =>
    verifyPlainPair c p q G D H E D H
  case andR p q =>
    verifyPlainPair c p q G D H E D E
  case orL p q =>
    verifyPlainPair c p q G D H E G H


#print axioms plainExact
end StockIndexedSourcePRInferLocal
