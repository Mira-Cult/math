import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.RelativeNumericScan
import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.RelativeNumericCompare
import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.HenkinUNumericScans
import ParameterFreeReaders.BuchholzRelativeOrder
import ArithmeticCoding.PairingOrder
set_option autoImplicit false
namespace ClassicalBuchholz.RelativeWordHost
open ParameterFreeReaders.Buchholz.Relative
open Aperture.Bridge Aperture.Batch Aperture.Code
open Aperture.PRA Aperture.PRA.Packed
open ClassicalBuchholz.FullNumeric.ModelSyntax (node rawCases)
open scoped Aperture.PRA.Packed
noncomputable section

theorem pairNat (a b : Nat) : pairN a b=encode a b := by
  have h := pairE (.proj 0 : PR 2) (.proj 1 : PR 2) (cons a (cons b Fin.elim0))
  change (pair (.proj 0 : PR 2) (.proj 1)).eval (cons a (cons b Fin.elim0))=pairN a b at h
  rw [runPair] at h
  exact h.symm

theorem nodeNat (i a t : Nat) : node i a t=encode i (encode a t)+1 := by
  unfold node
  rw [pairNat,pairNat]
  rfl

def wordCode : Word Nat→Nat
  | .zero=>0
  | .atom a t=>node 0 a (wordCode t)
  | .pos i a t=>node i (wordCode a) (wordCode t)

def positive : Word Nat→Prop
  | .zero=>True
  | .atom _ t=>positive t
  | .pos i a t=>0 < i ∧ positive a ∧ positive t

theorem positiveLegal {n : Nat} {r : Nat→Nat→Prop} {w : Word Nat} (h : Legal n r w) : positive w := by
  induction w with
  | zero=>trivial
  | atom a t ih=>exact ih h.1
  | pos i a t ia it=>exact ⟨h.1.1,ia h.2.1,it h.2.2.1⟩

theorem childBound (i a t : Nat) : a<node i a t ∧ t<node i a t := by
  rw [nodeNat]
  exact ⟨Nat.lt_succ_of_le ((encode_leLeft a t).trans (encode_leRight i _)),
    Nat.lt_succ_of_le ((encode_leRight a t).trans (encode_leRight i _))⟩

def readWord : Nat→Word Nat
  | 0=>.zero
  | n+1=>
    let i := (decode n).1
    let a := (decode (decode n).2).1
    let t := (decode (decode n).2).2
    if i=0 then .atom a (readWord t)
    else .pos i (readWord a) (readWord t)
termination_by n => n
decreasing_by
  all_goals
    have h := childBound (decode n).1 (decode (decode n).2).1 (decode (decode n).2).2
    rw [nodeNat,encoded,encoded] at h
    first | exact h.1 | exact h.2

theorem readNode (i a t : Nat) :
    readWord (node i a t)=if i=0 then .atom a (readWord t) else .pos i (readWord a) (readWord t) := by
  rw [nodeNat,readWord]
  simp [decoded]

theorem readCode (w : Word Nat) (h : positive w) : readWord (wordCode w)=w := by
  induction w with
  | zero=>simp [wordCode,readWord]
  | atom a t ih=>simp [wordCode,readNode,ih h]
  | pos i a t ia it=>simp [wordCode,readNode,Nat.ne_of_gt h.1,ia h.2.1,it h.2.2]

theorem codeRead (n : Nat) : wordCode (readWord n)=n := by
  induction n using Nat.strongRecOn with
  | ind n ih=>
    cases n with
    | zero=>simp [readWord,wordCode]
    | succ n=>
      let i:=(decode n).1
      let a:=(decode (decode n).2).1
      let t:=(decode (decode n).2).2
      have h : node i a t=n+1 := by rw [nodeNat];simp [i,a,t,encoded]
      have bounds := childBound i a t
      rw [h] at bounds
      rw [←h,readNode]
      by_cases e:i=0
      · simp [e,wordCode,ih t bounds.2]
      · simp [e,wordCode,ih a bounds.1,ih t bounds.2]

theorem readPositive (n : Nat) : positive (readWord n) := by
  induction n using Nat.strongRecOn with
  | ind n ih=>
    cases n with
    | zero=>simp [readWord,positive]
    | succ n=>
      let i:=(decode n).1
      let a:=(decode (decode n).2).1
      let t:=(decode (decode n).2).2
      have h : node i a t=n+1 := by rw [nodeNat];simp [i,a,t,encoded]
      have bounds := childBound i a t
      rw [h] at bounds
      rw [←h,readNode]
      by_cases e:i=0
      · simp [e,positive,ih t bounds.2]
      · simp [e,positive,Nat.pos_of_ne_zero e,ih a bounds.1,ih t bounds.2]

theorem codeInjective {a b : Word Nat} (ha : positive a) (hb : positive b) (h : wordCode a=wordCode b) : a=b :=
  (readCode a ha).symm.trans ((congrArg readWord h).trans (readCode b hb))
theorem natPackedLT (a b : Nat) : a<ₚb ↔ a<b := by
  change test minus b (a+1)=0 ↔ a<b
  rw [runMinus]
  omega

theorem atomBeforeIff {r : Nat→Nat→Prop} {x y : Nat} {t u : Word Nat} :
    Before r (.atom x t) (.atom y u) ↔ r x y ∨ (x=y∧Before r t u) := by
  constructor
  · intro h
    cases h with
    | atom h=>exact .inl h
    | atomTail h=>exact .inr ⟨rfl,h⟩
  · rintro (h|⟨rfl,h⟩)
    · exact .atom h
    · exact .atomTail h

theorem posBeforeIff {r : Nat→Nat→Prop} {i j : Nat} {a b t u : Word Nat} :
    Before r (.pos i a t) (.pos j b u) ↔ i<j∨(i=j∧(Before r a b∨(a=b∧Before r t u))) := by
  constructor
  · intro h
    cases h with
    | index h=>exact .inl h
    | arg h=>exact .inr ⟨rfl,.inl h⟩
    | tail h=>exact .inr ⟨rfl,.inr ⟨rfl,h⟩⟩
  · rintro (h|⟨rfl,h|⟨rfl,h⟩⟩)
    · exact .index h
    · exact .arg h
    · exact .tail h

def baseRel (r : PR 3) (p a b : Nat) := at3 r p a b=1

theorem natZ : (Z:Nat)=0 := rfl
theorem natO : (O:Nat)=1 := rfl
open ClassicalBuchholz.RelativeNumeric.ModelSyntax in
set_option linter.unusedSimpArgs false in
theorem compareWord (r : PR 3) (p : Nat) (irr : ∀ a,¬baseRel r p a a) :
    ∀ a b : Word Nat,positive a→positive b→
      (ClassicalBuchholz.RelativeNumeric.ModelSyntax.compare r p (wordCode a) (wordCode b)=1↔Before (baseRel r p) a b) := by
  intro a
  induction a with
  | zero=>
    intro b _ _
    cases b with
    | zero=>simp only [wordCode,←natZ]; rw [compareZeroRight,natZ];exact ⟨by intro h;contradiction,by intro h;cases h⟩
    | atom b u=>
      simp only [wordCode,←natZ]; rw [compareZeroLeft,ite_eq_right (ClassicalBuchholz.FullNumeric.ModelSyntax.nodeNonzero _ _ _),natO]
      exact ⟨fun _=>.zeroAtom,fun _=>rfl⟩
    | pos j b u=>
      simp only [wordCode,←natZ]; rw [compareZeroLeft,ite_eq_right (ClassicalBuchholz.FullNumeric.ModelSyntax.nodeNonzero _ _ _),natO]
      exact ⟨fun _=>.zeroPos,fun _=>rfl⟩
  | atom a t ih=>
    intro b ha hb
    cases b with
    | zero=>simp only [wordCode,←natZ]; rw [compareZeroRight,natZ];exact ⟨by intro h;contradiction,by intro h;cases h⟩
    | atom b u=>
      simp only [wordCode]; rw [compareNode,natPackedLT,atomBeforeIff]
      by_cases e:a=b
      · subst b
        have hr : ¬at3 r p a a=1 := irr a
        have ih':=ih u ha hb
        simp [hr,baseRel,ih']
      · simp [e,baseRel,natZ]
    | pos j b u=>
      simp only [wordCode]; rw [compareNode,natPackedLT,ite_eq_left hb.1]
      exact ⟨fun _=>.atomPos,fun _=>rfl⟩
  | pos i a t ia it=>
    intro b ha hb
    cases b with
    | zero=>simp only [wordCode,←natZ]; rw [compareZeroRight,natZ];exact ⟨by intro h;contradiction,by intro h;cases h⟩
    | atom b u=>
      simp only [wordCode]; rw [compareNode,natPackedLT,ite_eq_right (Nat.not_lt_zero _),ite_eq_right (Nat.ne_of_gt ha.1)]
      exact ⟨by intro h;contradiction,by intro h;cases h⟩
    | pos j b u=>
      simp only [wordCode]; rw [compareNode,natPackedLT,posBeforeIff,natZ,natO]
      by_cases l:i<j
      · simp [l,natO]
      · by_cases e:i=j
        · subst j
          rw [ite_eq_right l,ite_eq_left rfl]
          by_cases eq:a=b
          · subst b
            have hrec:=it u ha.2.2 hb.2.2
            simp [before_irrefl irr,l,hrec]
          · have nc:wordCode a≠wordCode b:=fun h=>eq (codeInjective ha.2.1 hb.2.1 h)
            rw [ite_eq_right nc,ite_eq_right (Nat.ne_of_gt ha.1)]
            simp [l,eq,ia b ha.2.1 hb.2.1]
        · simp [l,e]

open FiniteOrderAnalysis.HenkinRelativeWordOrder.Literal
open ClassicalBuchholz.RelativeNumeric.ModelSyntax (scan scanNode scanZero)

theorem zeroTagNat (i j : Nat) : at2 zeroTag i j=1↔j=0 := by
  change test zeroTag i j=1↔j=0
  unfold test zeroTag
  rw [runChoose]
  change (if j=0 then 1 else 0)=1↔j=0
  by_cases e:j=0 <;> simp [e]

theorem nzTagNat (i j : Nat) : at2 nzTag i j=1↔j≠0 := by
  change test nzTag i j=1↔j≠0
  unfold test nzTag
  rw [runChoose]
  change (if j=0 then 0 else 1)=1↔j≠0
  by_cases e:j=0 <;> simp [e]

theorem geTagNat (i j : Nat) : at2 geTag i j=1↔j≠0∧i≤j := by
  change test geTag i j=1↔j≠0∧i≤j
  unfold test geTag
  rw [runChoose,runLt]
  change (if j=0 then 0 else if j < i then 0 else 1)=1↔j≠0∧i≤j
  by_cases h:j=0
  · simp [h]
  · by_cases l:j < i
    · simp [h,l,Nat.not_le_of_gt l]
    · simp [h,l,Nat.le_of_not_gt l]

theorem gtTagNat (i j : Nat) : at2 gtTag i j=1↔i<j := by
  change test gtTag i j=1↔i<j
  unfold test gtTag
  rw [runLt]
  change (if i<j then 1 else 0)=1↔i<j
  by_cases e:i<j <;> simp [e]

theorem scanNodeIff (take enter emit : PR 2) (i j a t q : Nat) :
    scan take enter emit (node j a t) i q=1 ↔
    scan take enter emit t i q=1 ∨ (at2 take i j=1∧at2 emit j a=q) ∨
      (at2 enter i j=1∧scan take enter emit a i q=1) := by
  rw [scanNode,natZ,natO]
  by_cases ht:scan take enter emit t i q=1 <;>
    by_cases ha:at2 take i j=1∧at2 emit j a=q <;>
    by_cases he:at2 enter i j=1 <;> simp [ht,ha,he]

/-- Numeric external-support scan of the actual relative syntax. -/
theorem externalWord (w : Word Nat) (h : positive w) (q : Nat) :
    at3 externalPR (wordCode w) 0 q=1↔q∈Support w := by
  induction w with
  | zero=>change scan zeroTag nzTag (.proj 1) Z 0 q=1↔_;rw [scanZero,natZ];simp [Support]
  | atom a t ih=>
    change scan zeroTag nzTag (.proj 1) (node 0 a (wordCode t)) 0 q=1↔_
    rw [scanNodeIff]
    change (at3 externalPR (wordCode t) 0 q=1∨(at2 zeroTag 0 0=1∧a=q)∨
      (at2 nzTag 0 0=1∧_))↔_
    rw [zeroTagNat,nzTagNat,ih h]
    simp [Support,eq_comm,or_comm]
  | pos i a t ia it=>
    change scan zeroTag nzTag (.proj 1) (node i (wordCode a) (wordCode t)) 0 q=1↔_
    rw [scanNodeIff]
    change (at3 externalPR (wordCode t) 0 q=1∨(at2 zeroTag 0 i=1∧_)∨
      (at2 nzTag 0 i=1∧at3 externalPR (wordCode a) 0 q=1))↔_
    rw [zeroTagNat,nzTagNat,ia h.2.1,it h.2.2]
    simp [Support,Nat.ne_of_gt h.1,or_comm]

theorem generatorWord (w : Word Nat) (h : positive w) (i q : Nat) :
    at3 generatorPR (wordCode w) i q=1↔∃ a∈gen i w,wordCode a=q := by
  induction w with
  | zero=>change scan geTag geTag (.proj 1) Z i q=1↔_;rw [scanZero,natZ];simp [gen]
  | atom a t ih=>
    change scan geTag geTag (.proj 1) (node 0 a (wordCode t)) i q=1↔_
    rw [scanNodeIff]
    change (at3 generatorPR (wordCode t) i q=1∨(at2 geTag i 0=1∧_)∨(at2 geTag i 0=1∧_))↔_
    rw [geTagNat,ih h]
    simp [gen]
  | pos j a t ia it=>
    change scan geTag geTag (.proj 1) (node j (wordCode a) (wordCode t)) i q=1↔_
    rw [scanNodeIff]
    change (at3 generatorPR (wordCode t) i q=1∨(at2 geTag i j=1∧wordCode a=q)∨
      (at2 geTag i j=1∧at3 generatorPR (wordCode a) i q=1))↔_
    rw [geTagNat,ia h.2.1,it h.2.2]
    by_cases e:j < i
    · simp [gen,e,Nat.not_le_of_gt e]
    · have le:i≤j:=Nat.le_of_not_gt e
      simp [gen,e,le,Nat.ne_of_gt h.1,or_assoc,or_comm,or_and_right,exists_or]

def indices : Word Nat→List Nat
  | .zero=>[]
  | .atom _ t=>indices t
  | .pos i a t=>i::indices a++indices t

theorem boundWord (w : Word Nat) (h : positive w) (i q : Nat) :
    at3 boundPR (wordCode w) i q=1↔q∈indices w∧i<q := by
  induction w with
  | zero=>change scan gtTag nzTag (.proj 0) Z i q=1↔_;rw [scanZero,natZ];simp [indices]
  | atom a t ih=>
    change scan gtTag nzTag (.proj 0) (node 0 a (wordCode t)) i q=1↔_
    rw [scanNodeIff]
    change (at3 boundPR (wordCode t) i q=1∨(at2 gtTag i 0=1∧_)∨(at2 nzTag i 0=1∧_))↔_
    rw [gtTagNat,nzTagNat,ih h]
    simp [indices]
  | pos j a t ia it=>
    change scan gtTag nzTag (.proj 0) (node j (wordCode a) (wordCode t)) i q=1↔_
    rw [scanNodeIff]
    change (at3 boundPR (wordCode t) i q=1∨(at2 gtTag i j=1∧j=q)∨
      (at2 nzTag i j=1∧at3 boundPR (wordCode a) i q=1))↔_
    rw [gtTagNat,nzTagNat,ia h.2.1,it h.2.2]
    simp [indices,Nat.ne_of_gt h.1]
    constructor
    · rintro (⟨ht,lt⟩|⟨lt,e⟩|⟨ha,lt⟩)
      · exact ⟨.inr (.inr ht),lt⟩
      · exact ⟨.inl e.symm,e ▸ lt⟩
      · exact ⟨.inr (.inl ha),lt⟩
    · rintro ⟨e|ha|ht,lt⟩
      · exact .inr (.inl ⟨e ▸ lt,e.symm⟩)
      · exact .inr (.inr ⟨ha,lt⟩)
      · exact .inl ⟨ht,lt⟩

#print axioms externalWord
#print axioms generatorWord
#print axioms boundWord
#print axioms compareWord
#print axioms codeRead
#print axioms readCode
#print axioms readPositive
end
end ClassicalBuchholz.RelativeWordHost
