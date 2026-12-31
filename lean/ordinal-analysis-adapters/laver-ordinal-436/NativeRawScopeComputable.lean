import NativeRawReceiptComputable
import ArithmeticCodingMathlib.NumericCourse

namespace NativeQuery.NativeRawScopeComputable
open Aperture Aperture.Bridge Aperture.Code Aperture.ComputabilityBridge
open NativeLongAsk NativeLongAsk.ReceiptProofPlan.Numeric
open NativeQuery.NativeRawRootRoster NativeQuery.NativeRawReceiptComputable
open NativeQuery.NativeSyntaxPrimcodable ArithmeticCodingMathlib
open scoped NativeQuery.NativeSyntaxPrimcodable
attribute [local irreducible] leftPR rightPR

/-- Least required ambient type-variable depth. -/
def tyNeed : Ty→Nat
  | .var i=>i+1
  | .arr a b | .app a b=>max (tyNeed a) (tyNeed b)
  | .all _ b | .lam _ b=>tyNeed b-1

/-- Least required term and type-variable depths, simultaneously. -/
def tmNeed : Term→Nat×Nat
  | .var i=>(i+1,0)
  | .lam a t=>((tmNeed t).1-1,max (tyNeed a) (tmNeed t).2)
  | .app a b=>(max (tmNeed a).1 (tmNeed b).1,max (tmNeed a).2 (tmNeed b).2)
  | .gen _ t=>((tmNeed t).1,(tmNeed t).2-1)
  | .spec f a=>((tmNeed f).1,max (tmNeed f).2 (tyNeed a))
  | .ask f=>tmNeed f

theorem tyNeedExact (d : Nat) (a : Ty) : scopeTy d a=true ↔ tyNeed a≤d := by
  induction a generalizing d <;> simp_all [scopeTy,tyNeed,max_le_iff]
theorem tmNeedExact (d e : Nat) (t : Term) :
    scopeTm d e t=true ↔ (tmNeed t).1≤d ∧ (tmNeed t).2≤e := by
  induction t generalizing d e <;> simp_all [scopeTm,tmNeed,tyNeedExact,max_le_iff] <;> omega

def tyStep (_ : Unit) (n : Nat) (l : List Nat) : Nat :=
  let a:=previous 0 n l (leftNat n)
  let b:=previous 0 n l (rightNat n)
  if rawTag n=0 then leftNat n/2+1 else
  if rawTag n=1 ∨ rawTag n=4 then max a b else b-1

theorem leftPrim : Primrec leftNat := unaryNumericPrim leftPR
theorem rightPrim : Primrec rightNat := leftPrim.comp (unaryNumericPrim rightPR)
theorem tagPrim : Primrec rawTag := by
  exact (unaryNumericPrim (tagPR (.proj 0))).of_eq fun n=>tagPR_correct (.proj 0) (cons n Fin.elim0)

theorem tyStepPrim : Primrec (fun p : Unit×Nat×List Nat=>tyStep p.1 p.2.1 p.2.2) := by
  let n : Unit×Nat×List Nat→Nat := fun p=>p.2.1
  have hn : Primrec n := Primrec.fst.comp Primrec.snd
  have hL := leftPrim.comp hn
  have hR := rightPrim.comp hn
  have htag := tagPrim.comp hn
  have ha := (previous_prim 0).comp (hn.pair ((Primrec.snd.comp Primrec.snd).pair hL))
  have hb := (previous_prim 0).comp (hn.pair ((Primrec.snd.comp Primrec.snd).pair hR))
  exact Primrec.ite (Primrec.eq.comp htag (Primrec.const 0))
    (Primrec.succ.comp (Primrec.nat_div.comp hL (Primrec.const 2)))
    (Primrec.ite ((Primrec.eq.comp htag (Primrec.const 1)).or (Primrec.eq.comp htag (Primrec.const 4)))
      (Primrec.nat_max.comp ha hb) (Primrec.nat_sub.comp hb (Primrec.const 1)))

def tyNeedCode (n : Nat) := courseValue tyStep () n
theorem tyNeedCodePrim : Primrec tyNeedCode := (courseValue_prim _ tyStepPrim).comp (Primrec.const ()) Primrec.id

theorem tyPrev (n j : Nat) (h : j<n) :
    previous 0 n (courseTable tyStep () n) j=tyNeedCode j :=
  previous_correct 0 tyStep () n j h

theorem tyNeedCodeExact (a : Ty) : tyNeedCode (tyCode a)=tyNeed a := by
  induction a with
  | var i=>simp [tyNeedCode,courseValue,tyStep,tyNeed]
  | arr a b ia ib=>
    have lt := child_lt (tyCode (.arr a b)) (by have := tyCode_pos (.arr a b);omega)
    simp only [tyArrL,tyArrR] at lt
    change tyStep () (tyCode (.arr a b)) _=_
    simp only [tyStep,tyArrL,tyArrR,tyTag_exact,tyTag,tyNeed,tyPrev _ _ lt.1,tyPrev _ _ lt.2]
    simp [ia,ib]
  | all k b ih=>
    have lt := (child_lt (tyCode (.all k b)) (by have := tyCode_pos (.all k b);omega)).2
    rw [tyAllR] at lt
    change tyStep () (tyCode (.all k b)) _=_
    simp only [tyStep,tyAllR,tyTag_exact,tyTag,tyNeed,tyPrev _ _ lt]
    simp [ih]
  | lam k b ih=>
    have lt := (child_lt (tyCode (.lam k b)) (by have := tyCode_pos (.lam k b);omega)).2
    rw [tyLamR] at lt
    change tyStep () (tyCode (.lam k b)) _=_
    simp only [tyStep,tyLamR,tyTag_exact,tyTag,tyNeed,tyPrev _ _ lt]
    simp [ih]
  | app f a if' ia=>
    have lt := child_lt (tyCode (.app f a)) (by have := tyCode_pos (.app f a);omega)
    simp only [tyAppL,tyAppR] at lt
    change tyStep () (tyCode (.app f a)) _=_
    simp only [tyStep,tyAppL,tyAppR,tyTag_exact,tyTag,tyNeed,tyPrev _ _ lt.1,tyPrev _ _ lt.2]
    simp [if',ia]

def tmStep (_ : Unit) (n : Nat) (l : List (Nat×Nat)) : Nat×Nat :=
  let a:=previous (0,0) n l (leftNat n)
  let b:=previous (0,0) n l (rightNat n)
  if rawTag n=0 then (leftNat n/2+1,0) else
  if rawTag n=1 then (b.1-1,max (tyNeedCode (leftNat n)) b.2) else
  if rawTag n=2 then (max a.1 b.1,max a.2 b.2) else
  if rawTag n=3 then (b.1,b.2-1) else
  if rawTag n=4 then (a.1,max a.2 (tyNeedCode (rightNat n))) else a

theorem tmStepPrim : Primrec (fun p : Unit×Nat×List (Nat×Nat)=>tmStep p.1 p.2.1 p.2.2) := by
  let n : Unit×Nat×List (Nat×Nat)→Nat := fun p=>p.2.1
  have hn : Primrec n := Primrec.fst.comp Primrec.snd
  have hL := leftPrim.comp hn
  have hR := rightPrim.comp hn
  have htag := tagPrim.comp hn
  have ha := (previous_prim (0,0)).comp (hn.pair ((Primrec.snd.comp Primrec.snd).pair hL))
  have hb := (previous_prim (0,0)).comp (hn.pair ((Primrec.snd.comp Primrec.snd).pair hR))
  have a1 := Primrec.fst.comp ha
  have a2 := Primrec.snd.comp ha
  have b1 := Primrec.fst.comp hb
  have b2 := Primrec.snd.comp hb
  exact Primrec.ite (Primrec.eq.comp htag (Primrec.const 0))
    ((Primrec.succ.comp (Primrec.nat_div.comp hL (Primrec.const 2))).pair (Primrec.const 0))
    (Primrec.ite (Primrec.eq.comp htag (Primrec.const 1))
      ((Primrec.nat_sub.comp b1 (Primrec.const 1)).pair (Primrec.nat_max.comp (tyNeedCodePrim.comp hL) b2))
    (Primrec.ite (Primrec.eq.comp htag (Primrec.const 2))
      ((Primrec.nat_max.comp a1 b1).pair (Primrec.nat_max.comp a2 b2))
    (Primrec.ite (Primrec.eq.comp htag (Primrec.const 3)) (b1.pair (Primrec.nat_sub.comp b2 (Primrec.const 1)))
    (Primrec.ite (Primrec.eq.comp htag (Primrec.const 4)) (a1.pair (Primrec.nat_max.comp a2 (tyNeedCodePrim.comp hR))) ha))))

def tmNeedCode (n : Nat) := courseValue tmStep () n
theorem tmNeedCodePrim : Primrec tmNeedCode := (courseValue_prim _ tmStepPrim).comp (Primrec.const ()) Primrec.id

theorem tmPrev (n j : Nat) (h : j<n) :
    previous (0,0) n (courseTable tmStep () n) j=tmNeedCode j :=
  previous_correct (0,0) tmStep () n j h

theorem tmNeedCodeExact (t : Term) : tmNeedCode (termCode t)=tmNeed t := by
  induction t with
  | var i=>simp [tmNeedCode,courseValue,tmStep,tmNeed]
  | lam a b ih=>
    have lt := (child_lt (termCode (.lam a b)) (by have := termCode_pos (.lam a b);omega)).2
    rw [termLamR] at lt
    change tmStep () (termCode (.lam a b)) _=_
    simp only [tmStep,termLamL,termLamR,rawTag_exact,termTag,tmNeed,tmPrev _ _ lt]
    simp [ih,tyNeedCodeExact]
  | app a b ia ib=>
    have lt := child_lt (termCode (.app a b)) (by have := termCode_pos (.app a b);omega)
    simp only [termAppL,termAppR] at lt
    change tmStep () (termCode (.app a b)) _=_
    simp only [tmStep,termAppL,termAppR,rawTag_exact,termTag,tmNeed,tmPrev _ _ lt.1,tmPrev _ _ lt.2]
    simp [ia,ib]
  | gen k b ih=>
    have lt := (child_lt (termCode (.gen k b)) (by have := termCode_pos (.gen k b);omega)).2
    rw [termGenR] at lt
    change tmStep () (termCode (.gen k b)) _=_
    simp only [tmStep,termGenR,rawTag_exact,termTag,tmNeed,tmPrev _ _ lt]
    simp [ih]
  | spec f a ih=>
    have lt := (child_lt (termCode (.spec f a)) (by have := termCode_pos (.spec f a);omega)).1
    rw [termSpecL] at lt
    change tmStep () (termCode (.spec f a)) _=_
    simp only [tmStep,termSpecL,termSpecR,rawTag_exact,termTag,tmNeed,tmPrev _ _ lt]
    simp [ih,tyNeedCodeExact]
  | ask f ih=>
    have lt := (child_lt (termCode (.ask f)) (by have := termCode_pos (.ask f);omega)).1
    rw [termAskL] at lt
    change tmStep () (termCode (.ask f)) _=_
    simp only [tmStep,termAskL,rawTag_exact,termTag,tmNeed,tmPrev _ _ lt]
    simp [ih]

theorem scopeTmPrim : Primrec (fun p : Nat×Nat×Term=>scopeTm p.1 p.2.1 p.2.2) := by
  have h : Primrec (fun p : Nat×Nat×Term=>tmNeedCode (termCode p.2.2)) := tmNeedCodePrim.comp (Primrec.encode.comp (Primrec.snd.comp Primrec.snd))
  have h' := ((Primrec.nat_le.comp (Primrec.fst.comp h) Primrec.fst).and
    (Primrec.nat_le.comp (Primrec.snd.comp h) (Primrec.fst.comp Primrec.snd))).decide
  refine h'.of_eq ?_
  intro p
  obtain ⟨d,e,t⟩:=p
  change decide ((tmNeedCode (termCode t)).1≤d ∧ (tmNeedCode (termCode t)).2≤e)=scopeTm d e t
  rw [tmNeedCodeExact]
  apply Bool.eq_iff_iff.mpr
  simp [tmNeedExact]

#print axioms tmNeedCodeExact
#print axioms scopeTmPrim
#print axioms tyNeedCodeExact
#print axioms tyNeedCodePrim
end NativeQuery.NativeRawScopeComputable
