import L2LogicMathlib436.SyntaxFold
import L2Logic.ACA0CertificateCode
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.CodedOmega
open PALogic.Spec.PA L2Logic.ACA0

def termOccursFold : TermFold Nat Bool where
  bad := false
  var := fun x y=>decide (x=y)
  zero := fun _=>false
  succ := fun _ _ v=>v
  add := fun _ _ _ a b=>a||b
  mul := fun _ _ _ a b=>a||b

theorem termOccursFold_prim : termOccursFold.PR where
  var := Primrec.eq.decide
  zero := Primrec.const false
  succ := Primrec.snd.comp Primrec.snd
  add := Primrec.or.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))) (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  mul := Primrec.or.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))) (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))

def termOccurs := termOccursFold.raw
theorem termOccurs_prim : Primrec₂ termOccurs := termOccursFold.raw_prim termOccursFold_prim
theorem termOccurs_code (x : Nat) (t : Term) : termOccurs x (termCode t)=true ↔ x∈t.vars := by
  unfold termOccurs
  rw [TermFold.raw_code]
  induction t <;> simp_all [termOccursFold,TermFold.run,Term.vars]

def termSubFold : TermFold (Nat × Nat) Nat where
  bad := 0
  var := fun a x=>if a.1=x then a.2 else pair 0 x
  zero := fun _=>pair 1 0
  succ := fun _ _ v=>pair 2 v
  add := fun _ _ _ a b=>pair 3 (pair a b)
  mul := fun _ _ _ a b=>pair 4 (pair a b)

theorem termSubFold_prim : termSubFold.PR where
  var := Primrec.ite (Primrec.eq.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
    (Primrec.snd.comp Primrec.fst) (pair_prim.comp (Primrec.const 0) Primrec.snd)
  zero := Primrec.const _
  succ := pair_prim.comp (Primrec.const 2) (Primrec.snd.comp Primrec.snd)
  add := pair_prim.comp (Primrec.const 3) (pair_prim.comp
    (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))) (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
  mul := pair_prim.comp (Primrec.const 4) (pair_prim.comp
    (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))) (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))

def termSub := termSubFold.raw
theorem termSub_prim : Primrec₂ termSub := termSubFold.raw_prim termSubFold_prim
theorem termSub_code (x : Nat) (s t : Term) :
    termSub (x,termCode s) (termCode t)=termCode (t.subst x s) := by
  unfold termSub
  rw [TermFold.raw_code]
  induction t with
  | var y =>
    by_cases h : x=y
    · subst y; simp [termSubFold,TermFold.run,Term.subst]
    · simp [termSubFold,TermFold.run,Term.subst,termCode,h,Ne.symm h]
  | zero => rfl
  | succ t ih => simp [termSubFold,TermFold.run,Term.subst,termCode] at ih ⊢; exact ih
  | add t u ih jh => simp [termSubFold,TermFold.run,Term.subst,termCode] at ih jh ⊢; simp [ih,jh]
  | mul t u ih jh => simp [termSubFold,TermFold.run,Term.subst,termCode] at ih jh ⊢; simp [ih,jh]

def numFreeFold : FormFold Nat Bool where
  bad := false
  atom := fun x a c d=>termOccurs x c || (a≠2 && termOccurs x d)
  imp := fun _ _ _ p q=>p||q
  unary := fun x a y _ p=>p && !(a=5 && x=y)

def setFreeFold : FormFold Nat Bool where
  bad := false
  atom := fun X a _ d=>a=2 && X=d
  imp := fun _ _ _ p q=>p||q
  unary := fun X a Y _ p=>p && !(a=6 && X=Y)

def arithFold : FormFold Unit Bool where
  bad := false
  atom := fun _ _ _ _=>true
  imp := fun _ _ _ p q=>p&&q
  unary := fun _ a _ _ p=>p && (a≠6)

def numFree := numFreeFold.raw
def setFree := setFreeFold.raw
def arithRaw := arithFold.raw

theorem numFree_code (x : Nat) (p : L2.Form) : numFree x (formCode p)=true ↔ x∈p.freeNumVars := by
  unfold numFree
  rw [FormFold.raw_code]
  induction p <;> simp_all [numFreeFold,FormFold.run,L2.Form.freeNumVars,termOccurs_code]

theorem setFree_code (X : Nat) (p : L2.Form) : setFree X (formCode p)=true ↔ X∈p.freeSetVars := by
  unfold setFree
  rw [FormFold.raw_code]
  induction p <;> simp_all [setFreeFold,FormFold.run,L2.Form.freeSetVars]

theorem arithRaw_code (p : L2.Form) : arithRaw () (formCode p)=arithCheck p := by
  unfold arithRaw
  rw [FormFold.raw_code]
  induction p <;> simp_all [arithFold,FormFold.run,arithCheck]

#print axioms termOccurs_prim
#print axioms termOccurs_code
#print axioms termSub_prim
#print axioms termSub_code
#print axioms numFree_code
#print axioms setFree_code
#print axioms arithRaw_code
end L2Logic.CodedOmega

namespace L2Logic.CodedOmega
open PALogic.Spec.PA L2Logic.ACA0

/-- Helper projections for atom and unary callbacks, reducing tuple
projection bookkeeping without imposing a particular checker. -/
local notation "P1" => Primrec.fst
local notation "P2" => (Primrec.fst.comp Primrec.snd)
local notation "P3" => (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
local notation "P4" => (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
local notation "P5" => (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
local notation "Q4" => (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
local notation "K" => Primrec.const

theorem numFreeFold_prim : numFreeFold.PR where
  atom := Primrec.or.comp (termOccurs_prim.comp P1 P3)
    (Primrec.and.comp (Primrec.not.comp (Primrec.eq.decide.comp P2 (K 2))) (termOccurs_prim.comp P1 Q4))
  imp := Primrec.or.comp P4 P5
  unary := Primrec.and.comp P5 (Primrec.not.comp (Primrec.and.comp (Primrec.eq.decide.comp P2 (K 5)) (Primrec.eq.decide.comp P1 P3)))

theorem setFreeFold_prim : setFreeFold.PR where
  atom := Primrec.and.comp (Primrec.eq.decide.comp P2 (K 2)) (Primrec.eq.decide.comp P1 Q4)
  imp := Primrec.or.comp P4 P5
  unary := Primrec.and.comp P5 (Primrec.not.comp (Primrec.and.comp (Primrec.eq.decide.comp P2 (K 6)) (Primrec.eq.decide.comp P1 P3)))

theorem arithFold_prim : arithFold.PR where
  atom := K true
  imp := Primrec.and.comp P4 P5
  unary := Primrec.and.comp P5 (Primrec.not.comp (Primrec.eq.decide.comp P2 (K 6)))

theorem numFree_prim : Primrec₂ numFree := numFreeFold.raw_prim numFreeFold_prim
theorem setFree_prim : Primrec₂ setFree := setFreeFold.raw_prim setFreeFold_prim
theorem arithRaw_prim : Primrec₂ arithRaw := arithFold.raw_prim arithFold_prim

def safeNumFold : FormFold (Nat × Nat) Bool where
  bad := false
  atom := fun _ _ _ _=>true
  imp := fun _ _ _ p q=>p&&q
  unary := fun a tag y _ p=>if tag=5 then decide (y=a.1) || (!termOccurs y a.2 && p) else p

def safeSetFold : FormFold (Nat × Nat) Bool where
  bad := false
  atom := fun _ _ _ _=>true
  imp := fun _ _ _ p q=>p&&q
  unary := fun a tag Y _ p=>if tag=6 then decide (Y=a.1) || (decide (Y≠a.2) && p) else p

theorem safeNumFold_prim : safeNumFold.PR where
  atom := K true
  imp := Primrec.and.comp P4 P5
  unary := Primrec.ite (Primrec.eq.comp P2 (K 5))
    (Primrec.or.comp (Primrec.eq.decide.comp P3 (Primrec.fst.comp P1))
      (Primrec.and.comp (Primrec.not.comp (termOccurs_prim.comp P3 (Primrec.snd.comp P1))) P5)) P5

theorem safeSetFold_prim : safeSetFold.PR where
  atom := K true
  imp := Primrec.and.comp P4 P5
  unary := Primrec.ite (Primrec.eq.comp P2 (K 6))
    (Primrec.or.comp (Primrec.eq.decide.comp P3 (Primrec.fst.comp P1))
      (Primrec.and.comp (Primrec.not.comp (Primrec.eq.decide.comp P3 (Primrec.snd.comp P1))) P5)) P5

def safeNum := safeNumFold.raw
def safeSet := safeSetFold.raw
theorem safeNum_prim : Primrec₂ safeNum := safeNumFold.raw_prim safeNumFold_prim
theorem safeSet_prim : Primrec₂ safeSet := safeSetFold.raw_prim safeSetFold_prim

theorem termOccurs_false_code (x : Nat) (t : Term) : termOccurs x (termCode t)=false ↔ x∉t.vars := by
  rw [← Bool.not_eq_true,termOccurs_code]

theorem safeNum_code (x : Nat) (s : Term) (p : L2.Form) :
    safeNum (x,termCode s) (formCode p)=true ↔ safe0 x s p=true := by
  unfold safeNum
  rw [FormFold.raw_code]
  induction p <;> simp_all [safeNumFold,FormFold.run,safe0,termOccurs_false_code]

theorem safeSet_code (X Y : Nat) (p : L2.Form) :
    safeSet (X,Y) (formCode p)=safe1 X Y p := by
  unfold safeSet
  rw [FormFold.raw_code]
  induction p <;> simp_all [safeSetFold,FormFold.run,safe1]

#print axioms numFree_prim
#print axioms setFree_prim
#print axioms arithRaw_prim
#print axioms safeNum_prim
#print axioms safeNum_code
#print axioms safeSet_prim
#print axioms safeSet_code
end L2Logic.CodedOmega

namespace L2Logic.CodedOmega
open PALogic.Spec.PA L2Logic.ACA0
local notation "P1" => Primrec.fst
local notation "P2" => (Primrec.fst.comp Primrec.snd)
local notation "P3" => (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
local notation "P4" => (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
local notation "P5" => (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
local notation "Q4" => (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
local notation "K" => Primrec.const

def sub0Fold : FormFold (Nat × Nat) Nat where
  bad := 0
  atom := fun a tag c d=>pair tag (pair (termSub a c) (if tag=2 then d else termSub a d))
  imp := fun _ _ _ p q=>pair 3 (pair p q)
  unary := fun a tag y q v=>if tag=4 then pair 4 v else
    pair tag (pair y (if tag=5 ∧ y=a.1 then q else v))

def sub1Fold : FormFold (Nat × Nat) Nat where
  bad := 0
  atom := fun a tag c d=>pair tag (pair c (if tag=2 ∧ d=a.1 then a.2 else d))
  imp := fun _ _ _ p q=>pair 3 (pair p q)
  unary := fun a tag Y q v=>if tag=4 then pair 4 v else
    pair tag (pair Y (if tag=6 ∧ Y=a.1 then q else v))

theorem sub0Fold_prim : sub0Fold.PR where
  atom := pair_prim.comp P2 (pair_prim.comp (termSub_prim.comp P1 P3)
    (Primrec.ite (Primrec.eq.comp P2 (K 2)) Q4 (termSub_prim.comp P1 Q4)))
  imp := pair_prim.comp (K 3) (pair_prim.comp P4 P5)
  unary := Primrec.ite (Primrec.eq.comp P2 (K 4)) (pair_prim.comp (K 4) P5)
    (pair_prim.comp P2 (pair_prim.comp P3 (Primrec.ite
      ((Primrec.eq.comp P2 (K 5)).and (Primrec.eq.comp P3 (Primrec.fst.comp P1))) P4 P5)))

theorem sub1Fold_prim : sub1Fold.PR where
  atom := pair_prim.comp P2 (pair_prim.comp P3 (Primrec.ite
    ((Primrec.eq.comp P2 (K 2)).and (Primrec.eq.comp Q4 (Primrec.fst.comp P1))) (Primrec.snd.comp P1) Q4))
  imp := pair_prim.comp (K 3) (pair_prim.comp P4 P5)
  unary := Primrec.ite (Primrec.eq.comp P2 (K 4)) (pair_prim.comp (K 4) P5)
    (pair_prim.comp P2 (pair_prim.comp P3 (Primrec.ite
      ((Primrec.eq.comp P2 (K 6)).and (Primrec.eq.comp P3 (Primrec.fst.comp P1))) P4 P5)))

def sub0Raw := sub0Fold.raw
def sub1Raw := sub1Fold.raw
theorem sub0Raw_prim : Primrec₂ sub0Raw := sub0Fold.raw_prim sub0Fold_prim
theorem sub1Raw_prim : Primrec₂ sub1Raw := sub1Fold.raw_prim sub1Fold_prim

theorem sub0Raw_code (x : Nat) (s : Term) (p : L2.Form) :
    sub0Raw (x,termCode s) (formCode p)=formCode (p.subst0 x s) := by
  unfold sub0Raw
  rw [FormFold.raw_code]
  induction p with
  | eq t u => simp [sub0Fold,FormFold.run,L2.Form.subst0,formCode,termSub_code]
  | lt t u => simp [sub0Fold,FormFold.run,L2.Form.subst0,formCode,termSub_code]
  | mem t X => simp [sub0Fold,FormFold.run,L2.Form.subst0,formCode,termSub_code]
  | imp p q ih jh => simp [sub0Fold,FormFold.run,L2.Form.subst0,formCode] at ih jh ⊢; simp [ih,jh]
  | neg p ih => simp [sub0Fold,FormFold.run,L2.Form.subst0,formCode] at ih ⊢; simp [ih]
  | all0 y p ih => by_cases h:y=x <;> simp_all [sub0Fold,FormFold.run,L2.Form.subst0,formCode]
  | all1 X p ih => simp [sub0Fold,FormFold.run,L2.Form.subst0,formCode] at ih ⊢; simp [ih]

theorem sub1Raw_code (X Y : Nat) (p : L2.Form) :
    sub1Raw (X,Y) (formCode p)=formCode (p.subst1 X Y) := by
  unfold sub1Raw
  rw [FormFold.raw_code]
  induction p with
  | eq t u => rfl
  | lt t u => rfl
  | mem t Z => by_cases h:Z=X <;> simp_all [sub1Fold,FormFold.run,L2.Form.subst1,formCode]
  | imp p q ih jh => simp [sub1Fold,FormFold.run,L2.Form.subst1,formCode] at ih jh ⊢; simp [ih,jh]
  | neg p ih => simp [sub1Fold,FormFold.run,L2.Form.subst1,formCode] at ih ⊢; simp [ih]
  | all0 x p ih => simp [sub1Fold,FormFold.run,L2.Form.subst1,formCode] at ih ⊢; simp [ih]
  | all1 Z p ih => by_cases h:Z=X <;> simp_all [sub1Fold,FormFold.run,L2.Form.subst1,formCode]

#print axioms sub0Raw_prim
#print axioms sub0Raw_code
#print axioms sub1Raw_prim
#print axioms sub1Raw_code
end L2Logic.CodedOmega
