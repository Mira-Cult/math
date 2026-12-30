import SourceProofTransport.Indexed.StockIndexedSourcePRWell
import SourceProofTransport.Indexed.StockIndexedSourcePREquality

set_option warningAsError true
set_option autoImplicit false

namespace StockIndexedSourcePRCut
open Aperture.Bridge Aperture.Code Aperture.Batch
open Z3Source
open StockIndexedUnifiedPRScaffold (vec)
open StockIndexedUnifiedPRPaint (pushPR runPush)
open StockIndexedUnifiedPRArithmetic
open StockIndexedSourcePRScope (packVec)
open StockIndexedSourcePRWell (wfPR wfFromWord)
open StockIndexedSourcePREquality (formInj listFormInj)
open Aperture.Tier.RigidLazyCompiler.SourceCodes (form seq)
open Aperture.KB (pack)

def readSeq : Option Seq → Nat
  | none => 0
  | some q => seq q

theorem seqNonzero (q : Seq) : seq q ≠ 0 := by
  rw [seq,packVec]
  simp [vec]

def cutLoc (a : Fm) (ok : Bool) (L R : Option Seq) : Option Seq :=
  if ok then
    match L,R with
    | some l,some r =>
      match l.suc,r.ant with
      | p::d, q::g =>
        if p=a && q=a && l.ant=g && d=r.suc then some ⟨g,d⟩ else none
      | _,_ => none
    | _,_ => none
  else none

theorem sourceLocal (c : Ctx) (a : Fm) (L R : Pf) :
    infer c (.cut a L R) = cutLoc a (a.wf c) (infer c L) (infer c R) := rfl

def firstVec {n : Nat} (c : PR n) : PR n := one first (one pred c)
def restVec {n : Nat} (c : PR n) : PR n := one second (one pred c)

def localPR : PR 4 :=
  let bit := PR.proj 0
  let a := PR.proj 1
  let L := PR.proj 2
  let R := PR.proj 3
  let antL := field L 0
  let sucL := field L 1
  let antR := field R 0
  let sucR := field R 1
  let U := restVec sucL
  let V := restVec antR
  eqIf bit (inc .zero)
    (chooseZero L .zero (chooseZero R .zero (chooseZero sucL .zero (chooseZero antR .zero
      (eqIf (firstVec sucL) a (eqIf (firstVec antR) a (eqIf antL V (eqIf U sucR
        (pushPR V (pushPR U .zero)) .zero) .zero) .zero) .zero))))) .zero

def model (bit a L R : Nat) : Nat :=
  let G := inspectWord L 0
  let D := inspectWord L 1
  let H := inspectWord R 0
  let E := inspectWord R 1
  let u := decode (D-1)
  let v := decode (H-1)
  if bit=1 then if L=0 then 0 else if R=0 then 0
  else if D=0 then 0 else if H=0 then 0 else
    if u.1=a then if v.1=a then if G=v.2 then if u.2=E then vec [v.2,u.2] else 0 else 0 else 0 else 0
  else 0

def run4 (p : PR 4) (a b c d : Nat) := p.eval (cons a (cons b (cons c (cons d Fin.elim0))))

theorem localRun (bit a L R : Nat) : run4 localPR bit a L R=model bit a L R := by
  unfold run4 localPR model firstVec restVec
  simp only [runEq,runChoose,runInc,runOne,runFirst,runSecond,runPred,fieldRun,runPush,PR.eval]
  rfl

theorem codedContexts {a b : List Fm} : vec (a.map form)=vec (b.map form) ↔ a=b := by
  simp only [← packVec,listFormInj.eq_iff]

theorem seqAnt (q : Seq) : inspectWord (seq q) 0 = vec (q.ant.map form) := by
  simp [seq,packVec,inspectVec]
theorem seqSuc (q : Seq) : inspectWord (seq q) 1 = vec (q.suc.map form) := by
  simp [seq,packVec,inspectVec]

set_option linter.unusedSimpArgs false in
theorem localExact (a : Fm) (ok : Bool) (L R : Option Seq) :
    run4 localPR ok.toNat (form a) (readSeq L) (readSeq R) = readSeq (cutLoc a ok L R) := by
  rw [localRun]
  cases ok
  case false => rfl
  case true =>
    cases L with
    | none => rfl
    | some l =>
      cases R with
      | none => simp [model,cutLoc,readSeq,seqNonzero]
      | some r =>
        change model 1 (form a) (seq l) (seq r) = readSeq (cutLoc a true (some l) (some r))
        rw [model,ite_eq_left rfl,ite_eq_right (seqNonzero l),ite_eq_right (seqNonzero r)]
        simp only [seqAnt,seqSuc]
        rcases l with ⟨G,D⟩
        rcases r with ⟨H,E⟩
        cases D with
        | nil => rfl
        | cons p D =>
          cases H with
          | nil => simp [cutLoc,readSeq,vec]
          | cons q H =>
            have dNZ : ¬ vec ((p::D).map form)=0 := by rw [List.map_cons,vec]; omega
            have hNZ : ¬ vec ((q::H).map form)=0 := by rw [List.map_cons,vec]; omega
            rw [ite_eq_right dNZ,ite_eq_right hNZ]
            simp only [List.map_cons,vec,Nat.add_sub_cancel,decoded,Prod.fst,Prod.snd]
            by_cases a₁ : p=a <;> by_cases a₂ : q=a <;> by_cases ctx : G=H <;> by_cases rhs : D=E <;>
              simp [cutLoc,readSeq,seq,packVec,formInj.eq_iff,codedContexts,a₁,a₂,ctx,rhs,vec]

theorem exactSourceCut (c : Ctx) (a : Fm) (L R : Pf) :
    run4 localPR (if test wfPR (form a) (vec c)=1 then 1 else 0) (form a)
      (readSeq (infer c L)) (readSeq (infer c R)) = readSeq (infer c (.cut a L R)) := by
  rw [sourceLocal]
  have b := localExact a (a.wf c) (infer c L) (infer c R)
  simp only [wfFromWord]
  cases o : a.wf c <;> simpa [o] using b

#print axioms exactSourceCut
end StockIndexedSourcePRCut
