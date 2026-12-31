import L2LogicMathlib436.SyntaxFold
import ArithmeticCodingMathlib.SerialPRFold

/-! Primitive-recursive evaluation of numerical terms on the original
finite shadowing assignment codes. No new encoding convention. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.CodedOmega
open PALogic.Spec.PA
open Aperture.KB

def assignmentWord (a : Assignment) : List Nat := a.map fun p=>pair p.1 p.2

theorem assignmentCode_word (a : Assignment) : assignmentCode a=pack (assignmentWord a) := by
  induction a with
  | nil=>rfl
  | cons p a ih=>
    cases p with
    | mk x v =>
      change pair (pair x v) (assignmentCode a)+1=pair (pair x v) (pack (assignmentWord a))+1
      rw [ih]

/-- Every number is an assignment code, using the same pairing. -/
def assignmentDecode (n : Nat) : Assignment := (unpack n).map unpair

theorem assignmentCode_decode (n : Nat) : assignmentCode (assignmentDecode n)=n := by
  rw [assignmentCode_word]
  have h : assignmentWord (assignmentDecode n)=unpack n := by
    simp only [assignmentWord,assignmentDecode,List.map_map]
    generalize unpack n=ls
    induction ls with
    | nil=>rfl
    | cons a ls ih=>
      simp only [List.map_cons,ih]
      congr 1
      exact Aperture.Batch.encoded a
  rw [h,pack_unpack]

def lookupRaw (a x : Nat) : Nat := (unpack a).foldr (fun n v=>if (unpair n).1=x then (unpair n).2 else v) 0

theorem lookupRaw_prim : Primrec₂ lookupRaw := by
  let h := Aperture.ComputabilityBridge.unpackPrim.comp (Primrec.fst : Primrec (Prod.fst : Nat × Nat→Nat))
  have g : Primrec₂ (fun (p : Nat × Nat) (q : Nat × Nat) => if (unpair q.1).1=p.2 then (unpair q.1).2 else q.2) :=
    Primrec.ite (Primrec.eq.comp (Primrec.fst.comp (unpair_prim.comp (Primrec.fst.comp Primrec.snd))) (Primrec.snd.comp Primrec.fst))
      (Primrec.snd.comp (unpair_prim.comp (Primrec.fst.comp Primrec.snd))) (Primrec.snd.comp Primrec.snd)
  exact Primrec.list_foldr h (Primrec.const 0) g

theorem lookupRaw_code (a : Assignment) (x : Nat) : lookupRaw (assignmentCode a) x=lookup a x := by
  induction a with
  | nil=>simp [lookupRaw,assignmentCode,unpack,lookup]
  | cons p a ih=>
    cases p with
    | mk y v=>
      rw [assignmentCode_word] at ih ⊢
      by_cases h:y=x
      · subst y; simp [lookupRaw,assignmentWord,unpack_pack,lookup]
      · simp [lookupRaw,assignmentWord,unpack_pack,lookup,←ih,h,Ne.symm h]

def pushRaw (x v a : Nat) := pair (pair x v) a+1

theorem pushRaw_prim : Primrec (fun p : Nat × Nat × Nat=>pushRaw p.1 p.2.1 p.2.2) :=
  Primrec.succ.comp (pair_prim.comp (pair_prim.comp Primrec.fst (Primrec.fst.comp Primrec.snd)) (Primrec.snd.comp Primrec.snd))

theorem pushRaw_code (x v : Nat) (a : Assignment) : pushRaw x v (assignmentCode a)=assignmentCode ((x,v)::a) := rfl

def termEvalFold : TermFold Nat Nat where
  bad := 0
  var := lookupRaw
  zero := fun _=>0
  succ := fun _ _ v=>v+1
  add := fun _ _ _ v w=>v+w
  mul := fun _ _ _ v w=>v*w

theorem termEvalFold_prim : termEvalFold.PR where
  var := lookupRaw_prim
  zero := Primrec.const 0
  succ := Primrec.succ.comp (Primrec.snd.comp Primrec.snd)
  add := Primrec.nat_add.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))) (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  mul := Primrec.nat_mul.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))) (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))

def evalTermRaw := termEvalFold.raw
theorem evalTermRaw_prim : Primrec₂ evalTermRaw := termEvalFold.raw_prim termEvalFold_prim

theorem evalTermRaw_code (a : Assignment) (t : Term) :
    evalTermRaw (assignmentCode a) (termCode t)=t.eval (lookup a) := by
  unfold evalTermRaw
  rw [TermFold.raw_code]
  induction t <;> simp_all [TermFold.run,termEvalFold,lookupRaw_code,Term.eval]

#print axioms assignmentCode_decode
#print axioms lookupRaw_prim
#print axioms lookupRaw_code
#print axioms evalTermRaw_prim
#print axioms evalTermRaw_code
end L2Logic.CodedOmega
