import NativeReceiptCodecProof
namespace NativeLongAsk.ReceiptProofPlan.Numeric
open NativeLongAsk Aperture.Bridge Aperture.Code NativeLazyReceipt NativeLazyReceipt.ReceiptPairing
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false
-- Literal PR terms, not informal membership of a broad class of algorithms.
def parityPR : PR 1 := .recN .zero (chooseZero (.proj 0) (inc .zero) .zero)
def halfPR : PR 1 := .recN .zero (add (.proj 0) (one parityPR (.proj 1)))

theorem parityPR_correct (n : Nat) : unary parityPR n=n%2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (chooseZero (.proj 0) (inc .zero) .zero : PR 2).eval
      (cons (unary parityPR n) (cons n Fin.elim0)) = _
    rw [runChoose,runInc]
    change (if unary parityPR n=0 then 1 else 0)=_
    rw [ih]
    split <;> omega

theorem halfPR_correct (n : Nat) : unary halfPR n=n/2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (add (.proj 0) (one parityPR (.proj 1)) : PR 2).eval
      (cons (unary halfPR n) (cons n Fin.elim0)) = _
    rw [runAdd,runOne]
    change unary halfPR n+unary parityPR n=_
    rw [ih,parityPR_correct]
    omega

def nativePairPR : PR 2 := pair (.proj 1) (.proj 0)
def atomPR : PR 1 := add (.proj 0) (.proj 0)
def forkPR : PR 2 := inc (one atomPR nativePairPR)
def leftPR : PR 1 := one second halfPR
def rightPR : PR 1 := one first halfPR

theorem nativePairPR_correct (a b : Nat) :
    test nativePairPR a b=triangle (a+b)+a := by
  rw [test,nativePairPR,runPair]
  change Aperture.Batch.encode b a=_
  simp [Aperture.Batch.encode,batch_triangle,Nat.add_comm]

theorem atomPR_correct (a : Nat) : unary atomPR a=2*a := by
  rw [unary,atomPR,runAdd]
  change a+a=2*a
  omega

theorem forkPR_correct (a b : Nat) :
    test forkPR a b=2*(triangle (a+b)+a)+1 := by
  rw [test,forkPR,runInc,runOne,atomPR_correct]
  change 2*test nativePairPR a b+1=_
  rw [nativePairPR_correct]

theorem leftPR_correct (n : Nat) : unary leftPR n=(diagPair (n/2)).1 := by
  rw [unary,leftPR,runOne]
  change unary second (unary halfPR n)=_
  rw [halfPR_correct,runSecond,batch_diag]

theorem rightPR_correct (n : Nat) : unary rightPR n=(diagPair (n/2)).2 := by
  rw [unary,rightPR,runOne]
  change unary first (unary halfPR n)=_
  rw [halfPR_correct,runFirst,batch_diag]

theorem forkPR_children (a b : Nat) :
    unary parityPR (test forkPR a b)=1 ∧
    unary leftPR (test forkPR a b)=a ∧
    unary rightPR (test forkPR a b)=b := by
  rw [forkPR_correct,parityPR_correct,leftPR_correct,rightPR_correct]
  have hdiv : (2*(triangle (a+b)+a)+1)/2=triangle (a+b)+a := by omega
  rw [hdiv,diagCode]
  exact ⟨by omega,rfl,rfl⟩

#print axioms parityPR_correct
#print axioms halfPR_correct
#print axioms forkPR_correct
#print axioms forkPR_children

end NativeLongAsk.ReceiptProofPlan.Numeric

namespace NativeLongAsk.ReceiptProofPlan.Numeric
open NativeLongAsk Aperture.Bridge Aperture.Code NativeLazyReceipt NativeLazyReceipt.ReceiptPairing
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false
def numeralPR {n : Nat} : Nat→PR n
  | 0 => .zero
  | n+1 => inc (numeralPR n)
theorem runNumeral {n} (k : Nat) (xs : Fin n→Nat) :
    (numeralPR k).eval xs=k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [numeralPR,runInc,ih]

def tCode (t : Term) : Nat := treeCode (encTerm t)
def mCode (m : MacroCode) : Nat := treeCode (encMacro m)
def bCode (b : Bool) : Nat := if b then 1 else 0
@[simp] theorem tCode_eq_iff (a b : Term) : tCode a=tCode b↔a=b := by
  constructor
  · intro h
    have e := congrArg (fun n=>decTerm (treeDecode n)) h
    simpa [tCode,tree_roundtrip] using e
  · intro h; cases h; rfl

def rawL (n : Nat) : Nat := unary leftPR n
def rawR (n : Nat) : Nat := unary rightPR n
def pairNat (a b : Nat) : Nat := test forkPR a (test forkPR b 2)
def leftNat (n : Nat) : Nat := unary leftPR n
def rightNat (n : Nat) : Nat := unary leftPR (unary rightPR n)

theorem pairNat_labels (a b : Nat) :
    pairNat a b%2=1 ∧ leftNat (pairNat a b)=a ∧ rightNat (pairNat a b)=b := by
  obtain ⟨hp,ha,hb⟩ := forkPR_children a (test forkPR b 2)
  exact ⟨by simpa [pairNat,parityPR_correct] using hp,
    ha,by unfold rightNat pairNat; rw [hb]; exact (forkPR_children b 2).2.1⟩

theorem child_lt (n : Nat) (h : n≠0) : leftNat n<n ∧ rightNat n<n := by
  simp [leftNat,rightNat,leftPR_correct,rightPR_correct]
  have h1 := diagPair_sum (n/2)
  have h2 := diagPair_sum ((diagPair (n/2)).2/2)
  omega

def leftOfPR {k : Nat} (n : PR k) : PR k := one leftPR n
def rightOfPR {k : Nat} (n : PR k) : PR k := one leftPR (one rightPR n)
theorem runLeftOf {k : Nat} (n : PR k) (xs) :
    (leftOfPR n).eval xs=leftNat (n.eval xs) := by rw [leftOfPR,runOne]; rfl
theorem runRightOf {k : Nat} (n : PR k) (xs) :
    (rightOfPR n).eval xs=rightNat (n.eval xs) := by rw [rightOfPR,runOne,runOne]; rfl

def prior (f : Nat→Nat) : Nat→List Nat
  | 0 => []
  | i+1 => f i::prior f i

theorem prior_lookup (f : Nat→Nat) (i j : Nat) (h : j<i) :
    (prior f i)[i-1-j]?.getD 0=f j := by
  induction i with
  | zero => omega
  | succ i ih =>
    by_cases e : j=i
    · subst j; simp [prior]
    · have hj : j<i := by omega
      have e' : i+1-1-j=(i-1-j)+1 := by omega
      rw [e',prior,List.getElem?_cons_succ]
      exact ih hj

theorem prior_length (f : Nat→Nat) (i : Nat) : (prior f i).length=i := by
  induction i <;> simp_all [prior]

def lookupPR {k : Nat} (t i j : PR k) : PR k :=
  hd (two (iterate tails) (sub i (inc j)) t)

theorem lookupPR_prior {k : Nat} (t i j : PR k) (xs) (f : Nat→Nat)
    (he : t.eval xs=Aperture.KB.pack (prior f (i.eval xs))) (hlt : j.eval xs<i.eval xs) :
    (lookupPR t i j).eval xs=f (j.eval xs) := by
  rw [lookupPR,runHd,runTwo,runSub,runInc,he,dropCode]
  have hidx : i.eval xs-(j.eval xs+1)=i.eval xs-1-j.eval xs := by omega
  rw [hidx]
  have h := prior_lookup f (i.eval xs) (j.eval xs) hlt
  cases e : (prior f (i.eval xs)).drop (i.eval xs-1-j.eval xs) with
  | nil =>
    have hlen := congrArg List.length e
    simp [List.length_drop,prior_length] at hlen
    omega
  | cons x rest =>
    have hp := List.getElem?_drop (xs:=prior f (i.eval xs)) (i:=i.eval xs-1-j.eval xs) (j:=0)
    rw [e] at hp
    simp at hp
    rw [← hp] at h
    simpa [Aperture.KB.pack,Aperture.Batch.decoded] using h

def wordLookup (w i : Nat) : Nat := (Aperture.KB.unpack w)[i]?.getD 0
def wordAt {k : Nat} (w i : PR k) : PR k :=
  hd (two (iterate tails) i w)
theorem wordAt_correct {k} (w i : PR k) (xs) :
    (wordAt w i).eval xs=wordLookup (w.eval xs) (i.eval xs) := by
  rw [wordAt,runHd,runTwo]
  have e := dropCode (i.eval xs) (Aperture.KB.unpack (w.eval xs))
  rw [Aperture.KB.pack_unpack] at e
  rw [e]
  unfold wordLookup
  let l := Aperture.KB.unpack (w.eval xs)
  have hp := List.getElem?_drop (xs:=l) (i:=i.eval xs) (j:=0)
  cases e : l.drop (i.eval xs) with
  | nil =>
    rw [e] at hp
    change none=l[i.eval xs]? at hp
    rw [← hp]
    rfl
  | cons x rest =>
    rw [e] at hp
    change some x=l[i.eval xs]? at hp
    rw [← hp]
    simp [Aperture.KB.pack,Aperture.Batch.decoded]

def andPR {k : Nat} (a b : PR k) : PR k :=
  eqIf a (numeralPR 1) b .zero
def eqBit {k : Nat} (a b : PR k) : PR k := eqIf a b (numeralPR 1) .zero
def nonzeroBit {k : Nat} (a : PR k) : PR k := chooseZero a .zero (numeralPR 1)
theorem andPR_true {k} (a b : PR k) (xs) :
    (andPR a b).eval xs=1 ↔ a.eval xs=1 ∧ b.eval xs=1 := by
  rw [andPR,runEq,runNumeral]
  split <;> simp_all [PR.eval]
theorem eqBit_true {k} (a b : PR k) (xs) :
    (eqBit a b).eval xs=1 ↔ a.eval xs=b.eval xs := by
  rw [eqBit,runEq,runNumeral]
  split <;> simp_all [PR.eval]
theorem nonzeroBit_true {k} (a : PR k) (xs) :
    (nonzeroBit a).eval xs=1 ↔ a.eval xs≠0 := by
  rw [nonzeroBit,runChoose,runNumeral]
  split <;> simp_all [PR.eval]

def allPR {k : Nat} : List (PR k)→PR k
  | [] => numeralPR 1
  | a::as => andPR a (allPR as)
theorem allPR_true {k} (es : List (PR k)) (xs) :
    (allPR es).eval xs=1 ↔ ∀ e∈es,e.eval xs=1 := by
  induction es with
  | nil => simp [allPR,runNumeral]
  | cons a as ih => simp [allPR,andPR_true,ih]

def fieldPR {k : Nat} (row : PR k) (i : Nat) : PR k := wordAt row (numeralPR i)
theorem fieldPR_correct {k} (r : PR k) (i : Nat) (xs) :
    (fieldPR r i).eval xs=wordLookup (r.eval xs) i := by rw [fieldPR,wordAt_correct,runNumeral]

def MacroExact (prog : PR 3) : Prop :=
  ∀ q n m, prog.eval (cons (tCode q) (cons n (cons (mCode m) Fin.elim0))) =
    match checkMacro q n m with | none=>0 | some t=>tCode t+1

def QuietExact (qu : PR 1) : Prop := ∀ q, unary qu (tCode q)=bCode (quiet q)
def ActiveExact (ac : PR 1) : Prop := ∀ q, unary ac (tCode q)=bCode (active q)

def macroStatus : Option Term→Nat
  | none=>0 | some t=>tCode t+1
@[simp] theorem macroStatus_eq (o : Option Term) (t : Term) :
    macroStatus o=tCode t+1 ↔ o=some t := by
  cases o <;> simp [macroStatus]
theorem macroCorrect (mc : PR 3) (hmc : MacroExact mc) (q : Term) (n : Nat) (m : MacroCode) :
    mc.eval (cons (tCode q) (cons n (cons (mCode m) Fin.elim0)))=macroStatus (checkMacro q n m) := by
  rw [hmc]; cases checkMacro q n m <;> rfl
def packPR {k : Nat} : List (PR k) → PR k
  | [] => .zero
  | a::as => inc (pair a (packPR as))
theorem packPR_run {k} (ps : List (PR k)) (xs) : (packPR ps).eval xs=Aperture.KB.pack (ps.map (fun p=>p.eval xs)) := by
  induction ps with
  | nil=>rfl
  | cons p ps ih=>rw [packPR,runInc,runPair,ih]; rfl


end NativeLongAsk.ReceiptProofPlan.Numeric

namespace NativeLongAsk
open ReceiptProofPlan ReceiptProofPlan.Numeric
open Aperture.Bridge Aperture.Code
set_option maxHeartbeats 2000000
def termCode (t : Term) : Nat := treeCode (encTerm t)
def rightRaw (n : Nat) : Nat := unary rightPR n
def rawTag (n : Nat) : Nat :=
  let r := rightRaw n
  if r%2=0 then r/2 else rightRaw r/2

def termTag : Term→Nat
  | .var _=>0 | .lam ..=>1 | .app ..=>2 | .gen ..=>3 | .spec ..=>4 | .ask ..=>5

theorem unaryForkTag (a k : Nat) :
    rawTag (test forkPR a (2*k))=k := by
  unfold rawTag rightRaw
  rw [(forkPR_children a (2*k)).2.2]
  dsimp only
  rw [ite_eq_left (show (2*k)%2=0 by omega)]
  omega
theorem binaryForkTag (a b k : Nat) :
    rawTag (test forkPR a (test forkPR b (2*k)))=k := by
  unfold rawTag rightRaw
  rw [(forkPR_children a _).2.2]
  dsimp only
  have h := (forkPR_children b (2*k)).1
  rw [parityPR_correct] at h
  rw [h]
  rw [ite_eq_right (by decide : (1:Nat)≠0)]
  rw [(forkPR_children b _).2.2]
  omega

theorem treeCode_fork_tag (a b : Tree) : treeCode (.fork a b)=test forkPR (treeCode a) (treeCode b) := by
  rw [treeCode,forkPR_correct]
theorem treeCode_atom_tag (n : Nat) : treeCode (.atom n)=2*n := rfl

theorem rawTag_exact (t : Term) : rawTag (termCode t)=termTag t := by
  cases t with
  | var i =>
    simp only [termCode,encTerm,encNat,treeCode_fork_tag,treeCode_atom_tag,termTag]
    exact unaryForkTag _ 0
  | lam a b =>
    simp only [termCode,encTerm,treeCode_fork_tag,treeCode_atom_tag,termTag]
    exact binaryForkTag _ _ 1
  | app f a =>
    simp only [termCode,encTerm,treeCode_fork_tag,treeCode_atom_tag,termTag]
    exact binaryForkTag _ _ 2
  | gen k b =>
    simp only [termCode,encTerm,treeCode_fork_tag,treeCode_atom_tag,termTag]
    exact binaryForkTag _ _ 3
  | spec f a =>
    simp only [termCode,encTerm,treeCode_fork_tag,treeCode_atom_tag,termTag]
    exact binaryForkTag _ _ 4
  | ask f =>
    simp only [termCode,encTerm,treeCode_fork_tag,treeCode_atom_tag,termTag]
    exact unaryForkTag _ 5

def rawIsValue (n : Nat) : Bool := rawTag n==1 || rawTag n==3
theorem rawIsValue_exact (t : Term) : rawIsValue (termCode t)=isValue t := by
  rw [rawIsValue,rawTag_exact]
  cases t <;> rfl

end NativeLongAsk

namespace NativeLongAsk
open ReceiptProofPlan ReceiptProofPlan.Numeric
open Aperture.Bridge Aperture.Code
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false
def rawMode (n : Nat) : Nat :=
  let tag := rawTag n
  let f := leftNat n
  let a := rightNat n
  if _h : n=0 then 0 else
    if tag=2 then
      if rawIsValue f then
        if rawIsValue a then if rawTag f=1 then 1 else 0
        else rawMode a
      else rawMode f
    else if tag=4 then
      if rawIsValue f then if rawTag f=3 then 1 else 0 else rawMode f
    else if tag=5 then
      if rawIsValue f then 2 else rawMode f
    else 0
termination_by n
decreasing_by all_goals first | exact (child_lt n _h).1 | exact (child_lt n _h).2

theorem termCode_pos (t : Term) : termCode t>0 := by
  cases t <;> simp only [termCode,encTerm,treeCode] <;> omega

theorem left_term_app (f a : Term) : leftNat (termCode (.app f a))=termCode f := by
  simp only [termCode,encTerm,treeCode_fork_tag,treeCode_atom_tag]
  exact (forkPR_children _ _).2.1
theorem right_term_app (f a : Term) : rightNat (termCode (.app f a))=termCode a := by
  simp only [termCode,encTerm,treeCode_fork_tag,treeCode_atom_tag]
  unfold rightNat
  rw [(forkPR_children _ _).2.2]
  exact (forkPR_children _ _).2.1
theorem left_term_spec (f : Term) (a : Ty) : leftNat (termCode (.spec f a))=termCode f := by
  simp only [termCode,encTerm,treeCode_fork_tag,treeCode_atom_tag]
  exact (forkPR_children _ _).2.1
theorem left_term_ask (f : Term) : leftNat (termCode (.ask f))=termCode f := by
  simp only [termCode,encTerm,treeCode_fork_tag,treeCode_atom_tag]
  exact (forkPR_children _ _).2.1

theorem rawMode_exact (t : Term) : rawMode (termCode t)=sourceMode t := by
  induction t <;> rw [rawMode.eq_def,rawTag_exact] <;>
    simp [Nat.ne_of_gt (termCode_pos _),termTag,sourceMode,left_term_app,right_term_app,
      left_term_spec,left_term_ask,rawIsValue_exact,rawTag_exact, *]
  case app f a hf ha => cases f <;> simp [termTag,isValue] at * <;> rfl
  case spec f a hf => cases f <;> simp [termTag,isValue] at * <;> rfl

#print axioms mode_selected
#print axioms mode_total
#print axioms rawMode_exact
end NativeLongAsk

namespace NativeLongAsk
open ReceiptProofPlan ReceiptProofPlan.Numeric
open Aperture.Bridge Aperture.Code
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

def tagPR {k : Nat} (n : PR k) : PR k :=
  let r:=one rightPR n
  one halfPR (chooseZero (one parityPR r) r (one rightPR r))
theorem tagPR_correct {k} (n : PR k) (xs) : (tagPR n).eval xs=rawTag (n.eval xs) := by
  rw [tagPR,runOne,halfPR_correct,runChoose,runOne,parityPR_correct,runOne]
  unfold rawTag rightRaw
  by_cases h : unary rightPR (n.eval xs)%2=0
  · simp [h]
  · simp [h,runOne]

def valuePR {k : Nat} (n : PR k) : PR k :=
  eqIf (tagPR n) (numeralPR 1) (numeralPR 1) (eqBit (tagPR n) (numeralPR 3))
theorem valuePR_correct {k} (n : PR k) (xs) :
    (valuePR n).eval xs=bCode (rawIsValue (n.eval xs)) := by
  simp only [valuePR,runEq,tagPR_correct,runNumeral,eqBit]
  unfold rawIsValue bCode
  by_cases e : rawTag (n.eval xs)=1 <;> by_cases d : rawTag (n.eval xs)=3 <;> simp [e,d,PR.eval]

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
theorem sourceModeTable_correct (n : Nat) :
    unary sourceModeTable n=Aperture.KB.pack (prior rawMode n) := by
  induction n with
  | zero=>rfl
  | succ n ih=>
    change sourceModeStep.eval (cons (unary sourceModeTable n) (cons n Fin.elim0))=_
    let xs:=cons (unary sourceModeTable n) (cons n Fin.elim0)
    have ht : (PR.proj (0:Fin 2)).eval xs=Aperture.KB.pack (prior rawMode n):=ih
    have hn : (PR.proj (1:Fin 2)).eval xs=n:=rfl
    have hZ : (PR.zero:PR 2).eval xs=0:=rfl
    have hl (nz : n≠0) : (lookupPR (.proj (0:Fin 2)) (.proj 1) (leftOfPR (.proj 1))).eval xs=
        rawMode (leftNat n) := by
      apply lookupPR_prior _ _ _ _ _ ht
      rw [runLeftOf,hn]; exact (child_lt n nz).1
    have hr (nz : n≠0) : (lookupPR (.proj (0:Fin 2)) (.proj 1) (rightOfPR (.proj 1))).eval xs=
        rawMode (rightNat n) := by
      apply lookupPR_prior _ _ _ _ _ ht
      rw [runRightOf,hn]; exact (child_lt n nz).2
    change sourceModeStep.eval xs=_
    rw [sourceModeStep,runInc,runPair,runChoose,hn,ht]
    simp only [prior,Aperture.KB.pack]
    congr 2
    rw [rawMode.eq_def]
    by_cases e:n=0
    · simp [e,hZ]
    · simp only [e,ite_false,dite_eq_right,runEq,runNumeral,tagPR_correct,valuePR_correct,runLeftOf,runRightOf,hn,hZ,hl e,hr e]
      unfold eqBit
      simp only [runEq,runNumeral,tagPR_correct,runLeftOf,hn,hZ,bCode]
      by_cases hf:rawIsValue (leftNat n)=true <;> by_cases ha:rawIsValue (rightNat n)=true <;> simp [hf,ha]

def rawModePR : PR 1 := hd (one sourceModeTable (inc (.proj 0)))
theorem rawModePR_correct (n : Nat) : unary rawModePR n=rawMode n := by
  rw [unary,rawModePR,runHd,runOne,runInc]
  change (Aperture.Batch.decode (unary sourceModeTable (n+1)-1)).1=_
  rw [sourceModeTable_correct]
  simp [prior,Aperture.KB.pack,Aperture.Batch.decoded]

def quietPR : PR 1 :=
  eqIf (one rawModePR (.proj 0)) (numeralPR 1) .zero (numeralPR 1)
def activePR : PR 1 := eqBit (one rawModePR (.proj 0)) (numeralPR 2)
theorem quietPR_exact : QuietExact quietPR := by
  intro q
  have hc : tCode q=termCode q:=rfl
  unfold unary quietPR
  simp only [runEq,runOne,runNumeral]
  change (if unary rawModePR (tCode q)=1 then 0 else 1)=bCode (quiet q)
  rw [hc,rawModePR_correct,rawMode_exact]
  by_cases h : sourceMode q=1
  · have hn : quiet q=false := by
      cases e:quiet q
      · rfl
      · exact False.elim ((quietMode q).mp e h)
    simp [h,hn,bCode]
  · simp [h,(quietMode q).mpr h,bCode]

theorem activePR_exact : ActiveExact activePR := by
  intro q
  have hc : tCode q=termCode q:=rfl
  unfold unary activePR eqBit
  simp only [runEq,runOne,runNumeral]
  change (if unary rawModePR (tCode q)=2 then 1 else 0)=bCode (active q)
  rw [hc,rawModePR_correct,rawMode_exact]
  by_cases h : sourceMode q=2
  · simp [h,(activeMode q).mpr h,bCode]
  · have hn : active q=false := by
      cases e:active q
      · rfl
      · exact False.elim (h ((activeMode q).mp e))
    simp [h,hn,bCode]

#print axioms quietPR_exact
#print axioms activePR_exact
end NativeLongAsk

namespace NativeLongAsk.ReceiptProofPlan.Numeric
open Aperture.Bridge Aperture.Code
open NativeLazyReceipt NativeLazyReceipt.ReceiptPairing
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

def sourceCode (r : SourceReceipt) : Nat := treeCode (encSource r)
def sourcesCode (rs : List SourceReceipt) : Nat := treeCode (encSources rs)
def labelCode (o : Option Nat) : Nat := treeCode (encLabel o)
def SourceExact (p : PR 1) : Prop := ∀ r, unary p (sourceCode r)=bCode r.ok

def LPR {k : Nat} (p : PR k) : PR k := one leftPR p
def RPR {k : Nat} (p : PR k) : PR k := one rightPR p
theorem runLPR {k} (p : PR k) (xs) :
    (LPR p).eval xs=rawL (p.eval xs) := by rw [LPR,runOne]; rfl
theorem runRPR {k} (p : PR k) (xs) :
    (RPR p).eval xs=rawR (p.eval xs) := by rw [RPR,runOne]; rfl

theorem treeCode_fork (a b : Tree) : treeCode (.fork a b)=test forkPR (treeCode a) (treeCode b) := by
  rw [treeCode,forkPR_correct]

theorem treeCode_atom_tag (n : Nat) : treeCode (.atom n)=2*n := rfl
@[simp] theorem rawL_fork (a b : Nat) : rawL (test forkPR a b)=a := (forkPR_children a b).2.1
@[simp] theorem rawR_fork (a b : Nat) : rawR (test forkPR a b)=b := (forkPR_children a b).2.2

end NativeLongAsk.ReceiptProofPlan.Numeric

namespace NativeLongAsk.ReceiptProofPlan.Numeric
open Aperture.Bridge Aperture.Code
open NativeLazyReceipt NativeLazyReceipt.ReceiptPairing
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
theorem sourceCode_eq (r : SourceReceipt) :
    sourceCode r=test forkPR (tCode r.before)
      (test forkPR (tCode r.after) (test forkPR (labelCode r.label)
        (test forkPR (treeCode (encStep r.code)) 0))) := by
  cases r
  simp only [sourceCode,encSource,treeCode_fork,treeCode_atom_tag,tCode,labelCode]

theorem sourceHead (r : SourceReceipt) :
    rawL (sourceCode r)=tCode r.before ∧
      rawL (rawR (sourceCode r))=tCode r.after ∧
      rawL (rawR (rawR (sourceCode r)))=labelCode r.label := by
  simp only [sourceCode_eq,rawL_fork,rawR_fork,and_self]

end NativeLongAsk.ReceiptProofPlan.Numeric

namespace NativeLongAsk.ReceiptProofPlan.Numeric
open Aperture.Bridge Aperture.Code
open NativeLazyReceipt NativeLazyReceipt.ReceiptPairing
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
theorem sourceList (r : SourceReceipt) (rs : List SourceReceipt) :
    rawL (sourcesCode (r::rs))=sourceCode r ∧
    rawL (rawR (sourcesCode (r::rs)))=sourcesCode rs ∧
    sourcesCode rs<sourcesCode (r::rs) ∧ sourcesCode (r::rs)≠0 := by
  have h : sourcesCode (r::rs)=pairNat (sourceCode r) (sourcesCode rs) := by
    simp only [sourcesCode,encSources,treeCode_fork,treeCode_atom_tag,sourceCode,pairNat]
  -- This is precisely the NTerm pair encoding, carrying arbitrary codes.
  rw [h]
  have q:=pairNat_labels (sourceCode r) (sourcesCode rs)
  have e : pairNat (sourceCode r) (sourcesCode rs)≠0 := by
    intro H; have e:=q.1; rw [H] at e; exact Nat.zero_ne_one e
  have H := child_lt _ e
  exact ⟨q.2.1,q.2.2,by simpa only [q.2.2] using H.2,e⟩
end NativeLongAsk.ReceiptProofPlan.Numeric

namespace NativeLongAsk.ReceiptProofPlan.Numeric
open Aperture.Bridge Aperture.Code
open NativeLazyReceipt NativeLazyReceipt.ReceiptPairing
set_option maxHeartbeats 2000000
theorem macroCode_eq (m : MacroCode) :
    mCode m=test forkPR (sourceCode m.first) (test forkPR (sourcesCode m.rest) 0) := by
  cases m
  simp only [mCode,encMacro,treeCode_fork,treeCode_atom_tag,sourceCode,sourcesCode]
theorem macroFields (m : MacroCode) :
    rawL (mCode m)=sourceCode m.first ∧
    rawL (rawR (mCode m))=sourcesCode m.rest := by
  simp only [macroCode_eq,rawL_fork,rawR_fork,and_self]

def labelReplyPR {k : Nat} (n : PR k) : PR k := two forkPR (add n n) (numeralPR 2)
theorem labelReplyPR_run {k} (n : PR k) (xs) :
    (labelReplyPR n).eval xs=labelCode (.some (n.eval xs)) := by
  rw [labelReplyPR,runTwo,runAdd,runNumeral,forkPR_correct]
  simp only [labelCode,encLabel,encNat,treeCode]
  rw [show n.eval xs+n.eval xs=2*n.eval xs by omega]

end NativeLongAsk.ReceiptProofPlan.Numeric

namespace NativeLongAsk.ReceiptProofPlan.Numeric
open Aperture.Bridge Aperture.Code
open NativeLazyReceipt NativeLazyReceipt.ReceiptPairing
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false
def silentStepPR (src : PR 1) : PR 1 :=
  let state : PR 1 := .proj 0
  let rs := one first state
  let status := one second state
  let r := LPR rs
  let valid := allPR [eqBit (LPR r) (one pred status),eqBit (one src r) (numeralPR 1),
    eqBit (LPR (RPR (RPR r))) .zero]
  chooseZero status state (chooseZero rs state
    (pair (LPR (RPR rs)) (eqIf valid (numeralPR 1) (inc (LPR (RPR r))) .zero)))

def macroPR (qu src : PR 1) : PR 3 :=
  let t : PR 3 := .proj 0
  let n : PR 3 := .proj 1
  let mc : PR 3 := .proj 2
  let r := LPR mc
  let rs := LPR (RPR mc)
  let valid := allPR [eqBit (one qu t) (numeralPR 1),eqBit (LPR r) t,
    eqBit (one src r) (numeralPR 1),eqBit (LPR (RPR (RPR r))) (labelReplyPR n)]
  let init := pair rs (eqIf valid (numeralPR 1) (inc (LPR (RPR r))) .zero)
  let out := one second (two (iterate (silentStepPR src)) rs init)
  chooseZero out .zero (eqIf (one qu (one pred out)) (numeralPR 1) out .zero)

@[simp] theorem labelCode_inj (a b : Option Nat) : labelCode a=labelCode b ↔ a=b := by
  constructor
  · intro h
    have e:=congrArg (fun n=>decLabel (treeDecode n)) h
    simpa [labelCode,tree_roundtrip] using e
  · rintro rfl; rfl
@[simp] theorem labelCode_none : labelCode none=0 := rfl
@[simp] theorem labelCode_zero_iff (o : Option Nat) : labelCode o=0 ↔ o=none := by
  rw [← labelCode_none,labelCode_inj]
@[simp] theorem bCode_true (b : Bool) : bCode b=1 ↔ b=true := by cases b <;> decide

theorem silentStep_zero (src : PR 1) (rs : Nat) :
    unary (silentStepPR src) (Aperture.Batch.encode rs 0)=Aperture.Batch.encode rs 0 := by
  unfold unary silentStepPR
  rw [runChoose,runOne,runSecond]
  change (if (Aperture.Batch.decode (Aperture.Batch.encode rs 0)).2=0 then
    Aperture.Batch.encode rs 0 else _)=_
  rw [Aperture.Batch.decoded]
  rfl

theorem silentStep_nil (src : PR 1) (v : Nat) :
    unary (silentStepPR src) (Aperture.Batch.encode 0 v)=Aperture.Batch.encode 0 v := by
  unfold unary silentStepPR
  rw [runChoose,runOne,runSecond]
  change (if (Aperture.Batch.decode (Aperture.Batch.encode 0 v)).2=0 then
    Aperture.Batch.encode 0 v else _)=_
  rw [Aperture.Batch.decoded]
  split
  · rfl
  · rw [runChoose,runOne,runFirst]
    change (if (Aperture.Batch.decode (Aperture.Batch.encode 0 v)).1=0 then Aperture.Batch.encode 0 v else _)=_
    rw [Aperture.Batch.decoded]
    rfl

theorem silentStep_cons (src : PR 1) (hs : SourceExact src) (t : Term) (r : SourceReceipt)
    (rs : List SourceReceipt) :
    unary (silentStepPR src) (Aperture.Batch.encode (sourcesCode (r::rs)) (tCode t+1)) =
      Aperture.Batch.encode (sourcesCode rs)
        (if r.before=t ∧ r.ok=true ∧ r.label=none then tCode r.after+1 else 0) := by
  unfold SourceExact at hs
  let xs:=cons (Aperture.Batch.encode (sourcesCode (r::rs)) (tCode t+1)) Fin.elim0
  have h0 : (PR.proj (0:Fin 1)).eval xs=Aperture.Batch.encode (sourcesCode (r::rs)) (tCode t+1):=rfl
  have hs1:=sourceList r rs
  have hh:=sourceHead r
  have hPr : unary pred (tCode t+1)=tCode t := by rw [runPred]; omega
  unfold unary silentStepPR
  change (silentStepPR src).eval xs=_
  rw [silentStepPR,runChoose,runOne,runSecond,h0,Aperture.Batch.decoded]
  simp only [Nat.succ_ne_zero,ite_false,runChoose,runOne,runFirst,h0,Aperture.Batch.decoded,hs1.2.2.2,
    runPair,runLPR,runRPR,hs1.2.1]
  congr 1
  have ok : (allPR [eqBit (LPR (LPR (one first (.proj 0)))) (one pred (one second (.proj 0))),
      eqBit (one src (LPR (one first (.proj 0)))) (numeralPR 1),
      eqBit (LPR (RPR (RPR (LPR (one first (.proj 0)))))) .zero]).eval xs=1 ↔
        r.before=t ∧ r.ok=true ∧ r.label=none := by
    simp only [allPR_true,eqBit_true,runLPR,runRPR,runOne,runFirst,runSecond,runNumeral,h0,Aperture.Batch.decoded,
      hs1.1,hh.1,hh.2.2,hPr,hs,bCode_true,labelCode_zero_iff,List.mem_cons,List.mem_singleton,
      forall_eq_or_imp,forall_eq]
    simp [PR.eval,labelCode_zero_iff]
  rw [runEq,runNumeral,runInc,runLPR,runRPR,runLPR,runOne,runFirst,h0,Aperture.Batch.decoded,hs1.1,hh.2.1]
  simp only [ok,PR.eval]

def finishStatus (qu : PR 1) (n : Nat) : Nat :=
  if n=0 then 0 else if unary qu (n-1)=1 then n else 0

theorem silentLoop_invalid (src : PR 1) (w i : Nat) :
    unary second (loop (unary (silentStepPR src)) i (Aperture.Batch.encode w 0))=0 := by
  rw [frozen (silentStep_zero src w),runSecond,Aperture.Batch.decoded]

theorem silentLoop_correct (qu src : PR 1) (hq : QuietExact qu) (hs : SourceExact src)
    (i : Nat) (t : Term) (rs : List SourceReceipt) (h : sourcesCode rs≤i) :
    finishStatus qu (unary second (loop (unary (silentStepPR src)) i
      (Aperture.Batch.encode (sourcesCode rs) (tCode t+1))))=macroStatus (checkSilent t rs) := by
  unfold QuietExact at hq
  induction i generalizing t rs with
  | zero=>
    cases rs with
    | nil=>
      rw [show sourcesCode []=0 from rfl]
      change finishStatus qu (unary second (Aperture.Batch.encode 0 (tCode t+1)))=_
      rw [runSecond,Aperture.Batch.decoded]
      simp [finishStatus,Nat.add_sub_cancel,hq,checkSilent,macroStatus]
      split <;> simp_all
    | cons r rs=>
      have hn: sourcesCode (r::rs)≠0 := (sourceList r rs).2.2.2
      omega
  | succ i ih=>
    cases rs with
    | nil=>
      rw [show sourcesCode []=0 from rfl,frozen (silentStep_nil src _),runSecond,Aperture.Batch.decoded]
      simp [finishStatus,Nat.add_sub_cancel,hq,checkSilent,macroStatus]
      split <;> simp_all
    | cons r rs=>
      have hs' : sourcesCode rs≤i := by have e:=(sourceList r rs).2.2.1; omega
      rw [loopStep,silentStep_cons src hs]
      by_cases e:r.before=t ∧ r.ok=true ∧ r.label=none
      · simp only [e,ite_true,and_self]
        rw [ih r.after rs hs']
        simp [checkSilent,e.1,e.2.1,e.2.2]
      · simp only [e,ite_false]
        rw [silentLoop_invalid]
        have ne : ¬(r.before=t ∧ r.ok=true ∧ r.label.isNone=true) := by
          simpa using e
        simp [finishStatus,checkSilent,macroStatus,e,ne,beq_iff_eq,Bool.and_eq_true,and_assoc]

#print axioms silentLoop_correct
end NativeLongAsk.ReceiptProofPlan.Numeric

namespace NativeLongAsk.ReceiptProofPlan.Numeric
open Aperture.Bridge Aperture.Code
open NativeLazyReceipt NativeLazyReceipt.ReceiptPairing
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

theorem macroPR_exact (qu src : PR 1) (hq : QuietExact qu) (hs : SourceExact src) :
    MacroExact (macroPR qu src) := by
  intro t n c
  let xs:=cons (tCode t) (cons n (cons (mCode c) Fin.elim0))
  have h0 : (PR.proj (0:Fin 3)).eval xs=tCode t:=rfl
  have h1 : (PR.proj (1:Fin 3)).eval xs=n:=rfl
  have h2 : (PR.proj (2:Fin 3)).eval xs=mCode c:=rfl
  have hZ : (PR.zero : PR 3).eval xs=0:=rfl
  have hf:=macroFields c
  have hh:=sourceHead c.first
  let r:=LPR (.proj (2:Fin 3))
  let rs:=LPR (RPR (.proj (2:Fin 3)))
  let valid:=allPR [eqBit (one qu (.proj 0)) (numeralPR 1),eqBit (LPR r) (.proj 0),
    eqBit (one src r) (numeralPR 1),eqBit (LPR (RPR (RPR r))) (labelReplyPR (.proj 1))]
  let init:=pair rs (eqIf valid (numeralPR 1) (inc (LPR (RPR r))) .zero)
  let out:=one second (two (iterate (silentStepPR src)) rs init)
  have hr : r.eval xs=sourceCode c.first := by simp [r,runLPR,h2,hf.1]
  have hrs : rs.eval xs=sourcesCode c.rest := by simp [rs,runLPR,runRPR,h2,hf.2]
  have hv : valid.eval xs=1 ↔
      quiet t=true ∧ c.first.before=t ∧ c.first.ok=true ∧ c.first.label=some n := by
    unfold QuietExact at hq
    unfold SourceExact at hs
    simp [valid,allPR_true,eqBit_true,runOne,runLPR,runRPR,runNumeral,h0,h1,h2,hr,
      hh.1,hh.2.2,hq,hs,bCode_true,labelReplyPR_run,labelCode_inj,and_assoc]
  have hi : init.eval xs=Aperture.Batch.encode (sourcesCode c.rest)
      (if quiet t=true ∧ c.first.before=t ∧ c.first.ok=true ∧ c.first.label=some n
        then tCode c.first.after+1 else 0) := by
    simp [init,runPair,hrs,runEq,runNumeral,runInc,runLPR,runRPR,hr,hh.2.1,hZ,hv]
  have ho : out.eval xs=unary second (loop (unary (silentStepPR src)) (sourcesCode c.rest)
        (Aperture.Batch.encode (sourcesCode c.rest)
          (if quiet t=true ∧ c.first.before=t ∧ c.first.ok=true ∧ c.first.label=some n
            then tCode c.first.after+1 else 0))) := by
    simp [out,runOne,runTwo,runIterate,hrs,hi]
  change (macroPR qu src).eval xs=macroStatus (checkMacro t n c)
  change (chooseZero out .zero (eqIf (one qu (one pred out)) (numeralPR 1) out .zero)).eval xs=_
  simp only [runChoose,runEq,runOne,runNumeral,hZ]
  rw [runPred]
  change finishStatus qu (out.eval xs)=_
  rw [ho]
  by_cases h:quiet t=true ∧ c.first.before=t ∧ c.first.ok=true ∧ c.first.label=some n
  · simp only [h,ite_true,and_self]
    rw [silentLoop_correct qu src hq hs _ _ _ (Nat.le_refl _)]
    simp [checkMacro,h.1,h.2.1,h.2.2.1,h.2.2.2]
  · simp only [h,ite_false,silentLoop_invalid]
    simp [finishStatus,checkMacro,macroStatus,Bool.and_eq_true,decide_eq_true_eq,and_assoc,h]

#print axioms macroPR_exact
end NativeLongAsk.ReceiptProofPlan.Numeric

