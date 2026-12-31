import NativeQueryComputability.SourceExchangePlanCode
/-! Exact numerical source formula traversal for the Exchange plan.
All quantifier environments are finite replacement/gap data. -/
namespace NativeQuery.SourceExchangePlanCode
open Z3Source Aperture.Tier.Source Aperture.Tier.Source.Exchange
open Aperture.Tier (Ty)
open NativeQuery.SourceExchangePlan NativeQuery.SourceExchangeEnvironment
open NativeQuery.SourceLogicalEvents NativeQuery.SourceCheckEvents NativeQuery.SourceNumberEvents
open NativeQuery.SourceFormulaTypeComputable NativeQuery.SourceSignatureComputable
open NativeQuery.SourceEventComputable NativeQuery.SourceStableMachine
open NativeQuery.SourceTypeRename NativeQuery.SourceWalkFinish
open NativeQuery.AddressedTypeCoding
open Aperture.Batch (encode decode decoded encoded)
open Aperture.Graded.PrimitiveDescent.Index
open Aperture.Graded.PrimitiveDescent.Walk (form num term)
open Aperture.ComputabilityBridge Aperture.ComputabilityBridge.CanonicalStockCoding
open scoped NativeQuery.AddressedTypeCoding NativeQuery.NativeSyntaxPrimcodable
open scoped Aperture.ComputabilityBridge.CanonicalStockCoding

abbrev QPair := Quote×Quote
def quotes (p : PairPlan) : QPair := (quote p.1,quote p.2)
def qKeepP (a : Ty) : QPair := (qKeep a,qKeep a)
def qImp (p q : QPair) : QPair := (qArrow p.2 q.1,qArrow p.1 q.2)
def qNeg (p : QPair) := qImp p (qKeepP G)
def qAnd (p q : QPair) := qNeg (qImp p (qNeg q))
def qOr (p q : QPair) := qImp (qNeg p) (qNeg (qNeg q))
def qIff (p q : QPair) := qAnd (qImp p q) (qImp q p)
def qAll (s : Nat) (p : QPair) := if s=0 then (qNumber p.1,qNumber p.2) else (qSet (s-1) p.1,qSet (s-1) p.2)
def qEx (s : Nat) (p : QPair) := qNeg (qAll s (qNeg p))
def qBoth (a b : Nat) (p : EvidenceCode) : QPair := (qAtom false a b p,qAtom true a b p)
def memNCode (n i : Nat) := encode 2 (encode 0 (encode (encode 0 n) (encode 1 i)))
def memberCode (t i f : Nat) := encode 2 (encode (t+1) (encode (encode (t+1) i) (encode (t+2) f)))
def qLow (i j n : Nat) : QPair :=
  if i=j then qKeepP (.var i)
  else qBoth (memNCode n i) (memNCode n j) (0,n,i,j,0)
def qHigher (t i j x y : Nat) : QPair :=
  if i=j then
    if x=y then qKeepP (point t x i)
    else qBoth (memberCode t i x) (memberCode t j y) (1,t,x,y,i)
  else qBoth (memberCode t i x) (memberCode t j y) (2,t,i,j,x)
def qEqLow (p : PairEnv) (i j : Nat) : QPair :=
  qAll 0 (qIff (qLow (interpret p.1 0 i) (interpret p.2 0 i) (num (.var 0)))
    (qLow (interpret p.1 0 j) (interpret p.2 0 j) (num (.var 0))))
def qEqHigh (t : Nat) (p : PairEnv) (i j : Nat) : QPair :=
  qAll (t+1) (qIff (qHigher t 0 0 (interpret p.1 (t+1) i) (interpret p.2 (t+1) i))
    (qHigher t 0 0 (interpret p.1 (t+1) j) (interpret p.2 (t+1) j)))
theorem qKeepExact (a : Ty) : qKeepP a=quotes (keepP a) := rfl
theorem qImpExact (p q : PairPlan) : qImp (quotes p) (quotes q)=quotes (impP p q) := by simp [qImp,quotes,impP,qArrowExact]
theorem qNegExact (p : PairPlan) : qNeg (quotes p)=quotes (negP p) := by rw [qNeg,qKeepExact,qImpExact]; rfl
theorem qAndExact (p q : PairPlan) : qAnd (quotes p) (quotes q)=quotes (andP p q) := by rw [qAnd,qNegExact,qImpExact,qNegExact];rfl
theorem qOrExact (p q : PairPlan) : qOr (quotes p) (quotes q)=quotes (orP p q) := by rw [qOr,qNegExact,qNegExact,qNegExact,qImpExact];rfl
theorem qIffExact (p q : PairPlan) : qIff (quotes p) (quotes q)=quotes (iffP p q) := by rw [qIff,qImpExact,qImpExact,qAndExact];rfl
theorem qAllExact (s : SortTy) (p : PairPlan) : qAll s.level (quotes p)=quotes (allP s p) := by
  cases s <;> simp [qAll,SortTy.level,quotes,allP,qNumExact,qSetExact]
theorem qExExact (s : SortTy) (p : PairPlan) : qEx s.level (quotes p)=quotes (exP s p) := by rw [qEx,qNegExact,qAllExact,qNegExact];rfl
theorem qLowExact (i j : Nat) (t : NumTm) : qLow i j (num t)=quotes (lowP i j t) := by
  by_cases e:i=j <;> simp [qLow,lowP,e,quotes,quote,qBoth,qKeepP,keepP,Fm.memN,form,term,memNCode,ty,memTy,evidenceQuote,bothP,SortTy.level]
theorem qHigherExact (t : SortTy) (i j x y : Nat) : qHigher t.level i j x y=quotes (higherP t i j x y) := by
  by_cases h:i=j <;> by_cases k:x=y <;> simp [qHigher,higherP,h,k,quotes,quote,qBoth,qKeepP,keepP,memberCode,form,term,SortTy.level,evidenceQuote,bothP]
theorem qEqLowExact (p : PairEnv) (i j : Nat) : qEqLow p i j=quotes (eqLowP p i j) := by
  simp only [qEqLow,qLowExact]
  rw [qIffExact]
  exact qAllExact .nat _
theorem qEqHighExact (t : SortTy) (p : PairEnv) (i j : Nat) : qEqHigh t.level p i j=quotes (eqHighP t p i j) := by
  simp only [qEqHigh,qHigherExact,qIffExact]
  exact qAllExact (.set t) _

def ftag (n : Nat) := (decode n).1
def fbody (n : Nat) := (decode n).2
def fsort (n : Nat) := (decode (fbody n)).1
def fb (n : Nat) := (decode (fbody n)).2
def lterm (n : Nat) := (decode (fb n)).1
def rterm (n : Nat) := (decode (fb n)).2
def fHasChild (n : Nat) : Bool := decide (3≤ftag n ∧ ftag n≤8)
def fBinary (n : Nat) : Bool := decide (4≤ftag n ∧ ftag n≤6)
def fFirst (n : Nat) : Nat := if ftag n=3 then fbody n else if fBinary n then fsort n else fb n
def fSecond (n : Nat) : Nat := if fBinary n then fb n else 0
theorem fSumBound (n : Nat) (h : fHasChild n=true) : fFirst n+fSecond n+3≤n := by
  have ht : 3≤ftag n :=(of_decide_eq_true h).1
  have p:=FoldOps.pair_ge (decode n).1 (decode n).2
  have q:=FoldOps.pair_ge (decode (decode n).2).1 (decode (decode n).2).2
  rw [encoded] at p q
  by_cases e : ftag n=3
  · have hb : fBinary n=false := by simp [fBinary,e]
    simp [fFirst,fSecond,e,hb,fbody]
    unfold ftag at ht
    omega
  · cases he : fBinary n <;> simp [fFirst,fSecond,e,he,fsort,fbody,fb] <;>
      unfold ftag at ht <;> omega

theorem ftPrim : Primrec ftag := firstPrim
theorem fvPrim : Primrec fbody := secondPrim
theorem fsPrim : Primrec fsort := firstPrim.comp secondPrim
theorem fbPrim : Primrec fb := secondPrim.comp secondPrim
theorem fHasChildPrim : Primrec fHasChild :=
  ((Primrec.nat_le.comp (Primrec.const 3) ftPrim).and (Primrec.nat_le.comp ftPrim (Primrec.const 8))).decide
theorem fBinaryPrim : Primrec fBinary :=
  ((Primrec.nat_le.comp (Primrec.const 4) ftPrim).and (Primrec.nat_le.comp ftPrim (Primrec.const 6))).decide
theorem fFirstPrim : Primrec fFirst :=
  Primrec.ite (Primrec.eq.comp ftPrim (Primrec.const 3)) fvPrim ((Primrec.cond fBinaryPrim fsPrim fbPrim).of_eq fun n=>by cases fBinary n <;> rfl)
theorem fSecondPrim : Primrec fSecond := (Primrec.cond fBinaryPrim fbPrim (Primrec.const 0)).of_eq fun n=>by unfold fSecond;cases fBinary n <;> rfl
def fShape : NativeQuery.NumericTreeWalk.Shape :=
  ⟨fHasChild,fBinary,fFirst,fSecond,fHasChildPrim,fBinaryPrim,fFirstPrim,fSecondPrim,fSumBound⟩
def readSort (s : Nat) : SortTy := (Encodable.decode s).getD .nat
theorem readSortExact (s : SortTy) : readSort s.level=s := by
  change readSort (Encodable.encode s)=s
  simp [readSort,Encodable.encodek]
def fNext (p : PairEnv) (n : Nat) : PairEnv :=
  if 7≤ftag n then belowPair p (readSort (fsort n)) else p
def fFinish (p : PairEnv) (n : Nat) (a b : QPair) : QPair :=
  let k:=ftag n; let s:=fsort n; let x:=lterm n; let y:=rterm n
  let i:=(decode x).2; let j:=(decode y).2
  let xv:=(decode x).1; let yv:=(decode y).1
  if k=1 then
    if s=0 then qKeepP (jt G) else
    if xv≠0 ∧ yv≠0 then
      if s=1 then qEqLow p i j else qEqHigh (s-2) p i j
    else qKeepP G
  else if k=2 then
    if s=0 then
      if xv=0 ∧ yv≠0 then qLow (interpret p.1 0 j) (interpret p.2 0 j) i else qKeepP G
    else if xv≠0 ∧ yv≠0 then
      let t:=s-1
      qHigher t (interpret p.1 t i) (interpret p.2 t i)
        (interpret p.1 s j) (interpret p.2 s j)
    else qKeepP G
  else if k=3 then qNeg a else if k=4 then qImp a b else if k=5 then qAnd a b
  else if k=6 then qOr a b else if k=7 then qAll s a else if k=8 then qEx s a else qKeepP G
def fKit : NativeQuery.NumericTreeWalk.Kit PairEnv QPair := ⟨fNext,fun p _=>p,fFinish,qKeepP G⟩
def compilePlan (p : PairEnv) (n : Nat) := NativeQuery.NumericTreeWalk.walk fShape fKit p n

theorem compilePlanExact (p : PairEnv) (a : Fm) :
    compilePlan p (form a)=quotes (changeP p a) := by
  induction a generalizing p with
  | bot=>
    rw [compilePlan,NativeQuery.NumericTreeWalk.walk]
    simp [form,fShape,fHasChild,ftag,decoded,fKit,fFinish,changeP,qKeepExact]
  | eq s x y =>
    rw [compilePlan,NativeQuery.NumericTreeWalk.walk]
    cases s with
    | nat=>simp [form,fShape,fHasChild,ftag,decoded,fKit,fFinish,fsort,fbody,SortTy.level,changeP,qKeepExact]
    | set t=>
      cases t <;> cases x <;> cases y <;>
        simp [form,term,fShape,fHasChild,ftag,decoded,fKit,fFinish,fsort,fbody,fb,lterm,rterm,SortTy.level,changeP,
          qKeepExact,qEqLowExact,qEqHighExact]
  | mem s x y =>
    rw [compilePlan,NativeQuery.NumericTreeWalk.walk]
    cases s <;> cases x <;> cases y <;>
      simp [form,term,fShape,fHasChild,ftag,decoded,fKit,fFinish,fsort,fbody,fb,lterm,rterm,SortTy.level,changeP,
        qKeepExact,qLowExact,qHigherExact,lIndex,rIndex]
  | neg a ih=>
    rw [compilePlan,NativeQuery.NumericTreeWalk.walk]
    simp [form,fShape,fHasChild,ftag,decoded,fBinary,fFirst,fbody,fKit,fNext,fFinish,changeP]
    change qNeg (compilePlan p (form a))=_
    rw [ih,qNegExact]
  | imp a b ia ib=>
    rw [compilePlan,NativeQuery.NumericTreeWalk.walk]
    simp [form,fShape,fHasChild,ftag,decoded,fBinary,fFirst,fSecond,fbody,fsort,fb,fKit,fNext,fFinish,changeP]
    change qImp (compilePlan p (form a)) (compilePlan p (form b))=_
    rw [ia,ib,qImpExact]
  | and a b ia ib=>
    rw [compilePlan,NativeQuery.NumericTreeWalk.walk]
    simp [form,fShape,fHasChild,ftag,decoded,fBinary,fFirst,fSecond,fbody,fsort,fb,fKit,fNext,fFinish,changeP]
    change qAnd (compilePlan p (form a)) (compilePlan p (form b))=_
    rw [ia,ib,qAndExact]
  | or a b ia ib=>
    rw [compilePlan,NativeQuery.NumericTreeWalk.walk]
    simp [form,fShape,fHasChild,ftag,decoded,fBinary,fFirst,fSecond,fbody,fsort,fb,fKit,fNext,fFinish,changeP]
    change qOr (compilePlan p (form a)) (compilePlan p (form b))=_
    rw [ia,ib,qOrExact]
  | all s a ih=>
    rw [compilePlan,NativeQuery.NumericTreeWalk.walk]
    simp [form,fShape,fHasChild,ftag,decoded,fBinary,fFirst,fbody,fsort,fb,fKit,fNext,fFinish,readSortExact,changeP]
    change qAll s.level (compilePlan (belowPair p s) (form a))=_
    rw [ih,qAllExact]
  | ex s a ih=>
    rw [compilePlan,NativeQuery.NumericTreeWalk.walk]
    simp [form,fShape,fHasChild,ftag,decoded,fBinary,fFirst,fbody,fsort,fb,fKit,fNext,fFinish,readSortExact,changeP]
    change qEx s.level (compilePlan (belowPair p s) (form a))=_
    rw [ih,qExExact]
#print axioms compilePlanExact
end NativeQuery.SourceExchangePlanCode
