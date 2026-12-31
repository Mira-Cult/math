import L2LogicMathlib436.LiteralProofRows

/-! Original numeric certificate verifier as transparent primitive-recursive
syntax (rather than a program chosen from an extensional existence theorem). -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.CodedOmega.Literal
open Aperture.Bridge Aperture.Code Aperture.KB ArithmeticCodingMathlib
open L2Logic.ACA0

def chooseRows (rs : List (PR 1)) : PR 2 :=
  match rs with
  | []=>.zero
  | r::rs=>chooseZero (.proj 0) (one r (.proj 1)) (two (chooseRows rs) (one pred (.proj 0)) (.proj 1))

@[simp] theorem consTwoZero (a b : Nat) : cons a (cons b Fin.elim0) 0=a := rfl
@[simp] theorem consTwoOne (a b : Nat) : cons a (cons b Fin.elim0) 1=b := rfl

theorem chooseRowsExact (rs : List (PR 1)) (hs : List AxRow)
    (h : List.Forall₂ (fun f r=>∀ a, unary f a=infoCode (r.run (unpack a))) rs hs) (i a : Nat) :
    test (chooseRows rs) i a=infoCode (runRows hs i (unpack a)) := by
  induction h generalizing i with
  | nil=>rfl
  | cons h hh ih=>
    cases i with
    | zero=>
      simpa [chooseRows,test,runChoose,runOne,unary,PR.eval,runRows] using h a
    | succ i=>
      simpa [chooseRows,test,runChoose,runTwo,PR.eval,runRows,runOne,runPred] using ih i

def literalRows : List (PR 1) := [literalRow0,literalRow1,literalRow2,literalRow3,literalRow4,literalRow5,
  literalRow6,literalRow7,literalRow8,literalRow9,literalRow10,literalRow11,literalRow12,literalRow13,
  literalRow14,literalRow15,literalRow16,literalRow17,literalRow18,literalRow19,literalRow20]

theorem literalRowsExact :
    List.Forall₂ (fun f r=>∀ a, unary f a=infoCode (r.run (unpack a))) literalRows axRows := by
  unfold literalRows axRows
  exact .cons literalRow0Exact (.cons literalRow1Exact (.cons literalRow2Exact (.cons literalRow3Exact (.cons literalRow4Exact (.cons literalRow5Exact (.cons literalRow6Exact (.cons literalRow7Exact (.cons literalRow8Exact (.cons literalRow9Exact (.cons literalRow10Exact (.cons literalRow11Exact (.cons literalRow12Exact (.cons literalRow13Exact (.cons literalRow14Exact (.cons literalRow15Exact (.cons literalRow16Exact (.cons literalRow17Exact (.cons literalRow18Exact (.cons literalRow19Exact (.cons literalRow20Exact (.nil)))))))))))))))))))))

def axLiteral : PR 1 := two (chooseRows literalRows) (one first (.proj 0)) (one second (.proj 0))
set_option maxHeartbeats 2000000 in
theorem axLiteralExact (n : Nat) : unary axLiteral n=infoCode (axRaw n) := by
  rw [axLiteral,unary,runTwo,runOne,runOne]
  change test (chooseRows literalRows) (unary first n) (unary second n)=_
  rw [runFirst,runSecond]
  change test (chooseRows literalRows) (unpair n).1 (unpair n).2=_
  exact chooseRowsExact literalRows axRows literalRowsExact (unpair n).1 (unpair n).2

#print axioms axLiteralExact

def isEqPR {n : Nat} (a b : PR n) := eqIf a b (constant 1) .zero
def guardPR {n : Nat} (g v : PR n) := chooseZero g .zero v
def formHeightPR {n : Nat} (p : PR n) := one formHeightLiteral p

def axResultPR {n : Nat} (a : PR n) := chooseZero a .zero (somePR (inc (hd a)) (tl a))
def extraResultPR {n : Nat} (e p : PR n) :=
  guardPR (andPR (isEqPR e p) (nonzeroPR (formHeightPR p))) (somePR (inc (formHeightPR p)) p)
def mpResultPR {n : Nat} (p q a b : PR n) :=
  guardPR (andPR (nonzeroPR a) (andPR (nonzeroPR b)
    (andPR (isEqPR (tl a) (tagPair 3 p q)) (andPR (isEqPR (tl b) p)
      (andPR (nonzeroPR (formHeightPR p)) (nonzeroPR (formHeightPR q)))))))
    (somePR (inc (maxPR (maxPR (formHeightPR p) (formHeightPR q)) (maxPR (hd a) (hd b)))) q)
def genResultPR {n : Nat} (t x p a : PR n) :=
  guardPR (andPR (nonzeroPR a) (andPR (isEqPR (tl a) p) (nonzeroPR (formHeightPR p))))
    (somePR (inc (maxPR (formHeightPR p) (hd a))) (Aperture.Code.pair t (Aperture.Code.pair x p)))

section
attribute [local simp] isEqPR guardPR formHeightPR axResultPR extraResultPR mpResultPR genResultPR formHeightLiteral_exact
attribute [local simp] nonzeroPR somePR maxPRExact tagPairExact runChoose runEq runOne runConstant runInc runPair runHd runTl andPR_exact
@[local simp] theorem evalFormHeight (n : Nat) : formHeightLiteral.eval (cons n Fin.elim0)=formHeightCode n := formHeightLiteral_exact n
@[local simp] theorem decodeInfoPair (a b : Nat) : Aperture.Batch.decode (L2Logic.CodedOmega.pair a b)=(a,b) := unpair_pair a b
@[local simp] theorem pairNum (a b : Nat) : Aperture.Batch.encode a b=L2Logic.CodedOmega.pair a b := rfl
@[local simp] theorem evalZeroPR {n : Nat} (xs : Fin n→Nat) : (PR.zero : PR n).eval xs=0 := rfl

theorem axResultPRExact {n : Nat} (a : PR n) xs (r : RawInfo)
    (h:a.eval xs=infoCode r) : (axResultPR a).eval xs=infoCode (axResult r) := by
  cases r with
  | none=>simp [h,infoCode,axResult]
  | some r=>rcases r with ⟨h0,p⟩; simp [h,infoCode,axResult]

theorem extraResultPRExact {n : Nat} (e p : PR n) xs :
    (extraResultPR e p).eval xs=infoCode (extraResult (e.eval xs) (p.eval xs)) := by
  simp [extraResult,infoCode]
  by_cases he:e.eval xs=p.eval xs <;> by_cases hp:formHeightCode (p.eval xs)=0 <;>
    simp [he,hp]

theorem mpResultPRExact {n : Nat} (p q a b : PR n) xs (r s : RawInfo)
    (h:a.eval xs=infoCode r) (j:b.eval xs=infoCode s) :
    (mpResultPR p q a b).eval xs=infoCode (mpResult (p.eval xs) (q.eval xs) r s) := by
  cases r with
  | none=>simp [h,infoCode,mpResult]
  | some r=>
    cases s with
    | none=>simp [j,infoCode,mpResult]
    | some s=>
      rcases r with ⟨ha,ca⟩; rcases s with ⟨hb,cb⟩
      simp [h,j,infoCode,mpResult]
      by_cases hc:ca=L2Logic.CodedOmega.pair 3 (L2Logic.CodedOmega.pair (p.eval xs) (q.eval xs)) <;>
      by_cases hd:cb=p.eval xs <;> by_cases hp:formHeightCode (p.eval xs)=0 <;>
      by_cases hq:formHeightCode (q.eval xs)=0 <;> simp [hc,hd,hp,hq]

theorem genResultPRExact {n : Nat} (t x p a : PR n) xs (r : RawInfo)
    (h:a.eval xs=infoCode r) :
    (genResultPR t x p a).eval xs=infoCode (genResult (t.eval xs) (x.eval xs) (p.eval xs) r) := by
  cases r with
  | none=>simp [h,infoCode,genResult]
  | some r=>
    rcases r with ⟨ha,ca⟩
    simp [h,infoCode,genResult]
    by_cases hc:ca=p.eval xs <;> by_cases hp:formHeightCode (p.eval xs)=0 <;> simp [hc,hp]
end


def proofArg (i : Nat) : PR 3 := listArgPR i body
def proofStepPR : PR 3 :=
  isTag 0 (axResultPR (one axLiteral body))
    (isTag 1 (extraResultPR (.proj 0) body)
      (isTag 2 (guardPR (arityPR 4 body)
        (mpResultPR (proofArg 0) (proofArg 1) (back (proofArg 2)) (back (proofArg 3))))
        (isTag 3 (guardPR (arityPR 3 body)
          (genResultPR (constant 5) (proofArg 0) (proofArg 1) (back (proofArg 2))))
          (isTag 4 (guardPR (arityPR 3 body)
            (genResultPR (constant 6) (proofArg 0) (proofArg 1) (back (proofArg 2)))) .zero))))

def proofLiteral : PR 2 := two (paramCoursePR proofStepPR) (.proj 1) (.proj 0)
def proofEnv (e n : Nat) (ls : List RawInfo) := cons e (cons n (cons (pack (ls.map infoCode)) Fin.elim0))

section
attribute [local simp] proofEnv proofArg body tag runOne runFirst runSecond decode_eq_unpair
attribute [local simp] listArgPRExact arityPRExact runConstant
@[local simp] theorem proofEnvP0 (e n : Nat) (ls : List RawInfo) :
    (PR.proj 0 : PR 3).eval (proofEnv e n ls)=e := rfl
@[local simp] theorem evalProj3One (a b c : Nat) :
    (PR.proj 1 : PR 3).eval (cons a (cons b (cons c Fin.elim0)))=b := rfl
@[local simp] theorem proofEnvBody (e n : Nat) (ls : List RawInfo) :
    body.eval (proofEnv e n ls)=(unpair n).2 := by simp
@[local simp] theorem proofEnvArg (i e n : Nat) (ls : List RawInfo) :
    (proofArg i).eval (proofEnv e n ls)=arg i (unpack (unpair n).2) := by simp
@[local simp] theorem previousInfo (ls : List RawInfo) (i : Nat) :
    ((ls.map infoCode)[i]?).getD 0=infoCode (ls[i]?.getD none) := by
  simp only [List.getElem?_map]
  cases ls[i]? <;> rfl

theorem proofBackExact (i e n : Nat) (ls : List RawInfo) :
    (back (proofArg i)).eval (proofEnv e n ls)=
      infoCode (previous none n ls (arg i (unpack (unpair n).2))) := by
  rw [back,lookupPrevExact]
  simp [previous,List.getD_eq_getElem?_getD,unpack_pack,PR.eval]
  cases ls[n-1-arg i (unpack (unpair n).2)]? <;> rfl

theorem axProofStepExact (e n : Nat) (ls : List RawInfo) :
    (axResultPR (one axLiteral body)).eval (proofEnv e n ls)=infoCode (axResult (axRaw (unpair n).2)) := by
  apply axResultPRExact
  rw [runOne]
  rw [axLiteralExact,proofEnvBody]

theorem extraProofStepExact (e n : Nat) (ls : List RawInfo) :
    (extraResultPR (.proj 0) body).eval (proofEnv e n ls)=
      infoCode (extraResult e (unpair n).2) := by
  rw [extraResultPRExact,proofEnvP0,proofEnvBody]

theorem mpProofStepExact (e n : Nat) (ls : List RawInfo) :
    (mpResultPR (proofArg 0) (proofArg 1) (back (proofArg 2)) (back (proofArg 3))).eval
      (proofEnv e n ls)=infoCode (mpResult (arg 0 (unpack (unpair n).2)) (arg 1 (unpack (unpair n).2))
      (previous none n ls (arg 2 (unpack (unpair n).2))) (previous none n ls (arg 3 (unpack (unpair n).2)))) := by
  rw [mpResultPRExact _ _ _ _ _ _ _ (proofBackExact 2 e n ls) (proofBackExact 3 e n ls)]
  simp

theorem genProofStepExact (t e n : Nat) (ls : List RawInfo) :
    (genResultPR (constant t) (proofArg 0) (proofArg 1) (back (proofArg 2))).eval (proofEnv e n ls)=
      infoCode (genResult t (arg 0 (unpack (unpair n).2)) (arg 1 (unpack (unpair n).2))
      (previous none n ls (arg 2 (unpack (unpair n).2)))) := by
  rw [genResultPRExact _ _ _ _ _ _ (proofBackExact 2 e n ls)]
  simp

theorem proofStepPRExact (e n : Nat) (ls : List RawInfo) :
    step3 proofStepPR e n (pack (ls.map infoCode))=infoCode (proofStep e n ls) := by
  change proofStepPR.eval (proofEnv e n ls)=_
  simp only [proofStepPR,isTag,runEq,runConstant,guardPR,runChoose,arityPRExact,
    axProofStepExact,extraProofStepExact,mpProofStepExact,genProofStepExact]
  simp [proofStep,infoCode,bit,arg,PR.eval]
  by_cases h0:(unpair n).1=0 <;> by_cases h1:(unpair n).1=1 <;>
    by_cases h2:(unpair n).1=2 <;> by_cases h3:(unpair n).1=3 <;>
    by_cases h4:(unpair n).1=4 <;> by_cases hlen3:(unpack (unpair n).2).length=3 <;>
    by_cases hlen4:(unpack (unpair n).2).length=4 <;> simp_all
end

theorem proofLiteralExact (e n : Nat) :
    test proofLiteral e n=infoCode (proofRaw e n) := by
  rw [proofLiteral,test,runTwo]
  change test (paramCoursePR proofStepPR) n e=_
  exact courseExact id infoCode proofStepPR proofStep proofStepPRExact e n

#print axioms proofLiteralExact


def proofInfoPR : PR 3 := two proofLiteral (.proj 0) (one second (.proj 1))
def checkRawLiteral : PR 3 := andPR (nonzeroPR proofInfoPR)
  (andPR (isEqPR (hd proofInfoPR) (one first (.proj 1))) (isEqPR (tl proofInfoPR) (.proj 2)))

theorem checkRawLiteralExact (e n target : Nat) :
    step3 checkRawLiteral e n target=bit (checkRaw e n target) := by
  have h : proofInfoPR.eval (cons e (cons n (cons target Fin.elim0)))=
      infoCode (proofRaw e (unpair n).2) := by
    rw [proofInfoPR,runTwo,runOne]
    change test proofLiteral e (unary second n)=_
    rw [runSecond]
    exact proofLiteralExact e (unpair n).2
  simp only [checkRawLiteral,step3,andPR_exact,nonzeroPR,isEqPR,runChoose,runEq,runConstant,runHd,runTl,runOne,
    h,PR.eval,runFirst]
  cases he:proofRaw e (unpair n).2 with
  | none=>simp [infoCode,checkRaw,he,bit]
  | some r=>
    rcases r with ⟨u,v⟩
    simp [infoCode,checkRaw,he,bit,decode_eq_unpair,unpair_pair]
    by_cases hu:u=(unpair n).1 <;> by_cases hv:v=target <;> simp [hu,hv]

theorem checkRawLiteralCertificate (e target : L2Logic.L2.Form) (n : Nat) :
    step3 checkRawLiteral (formCode e) n (formCode target)=
      bit (Certificate.checkNat (fun q=>decide (q=e)) n target) := by
  rw [checkRawLiteralExact,checkRaw_exact]

#print axioms checkRawLiteralExact
#print axioms checkRawLiteralCertificate

end L2Logic.CodedOmega.Literal
