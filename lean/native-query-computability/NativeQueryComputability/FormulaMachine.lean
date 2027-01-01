import NativeQueryComputability.FormulaNumerics
import ArithmeticCodingMathlib.SerializedMachineCompiler

/-! Exact machine compilation of the arithmetic representation.
The only nonmaterialized constants are a finite roster of machines
for the certified PR numerical helper functions. The compiler's
numerical output is itself primitive recursive. -/
namespace NativeQuery.FormulaMachine
open Aperture Aperture.Batch Aperture.KB Aperture.Bridge
open Aperture.Graded.PrimitiveDescent.Walk (form)
open Aperture.Graded.PrimitiveDescent.Index (serial)
open Aperture.ComputabilityBridge
open NativeQuery.FormulaNumerics
open Nat.Partrec.Code
open Z3Source
noncomputable section
set_option maxRecDepth 10000

def helper (f : Nat→Nat) (h : Primrec f) : Machine :=
  Classical.choose (exists_code.mp (Partrec.nat_iff.mp h.to_comp.partrec))

theorem helperEval (f : Nat→Nat) (h : Primrec f) (x : Nat) :
    eval (helper f h) x=Part.some (f x) := by
  exact congrFun (Classical.choose_spec (exists_code.mp (Partrec.nat_iff.mp h.to_comp.partrec))) x

theorem leftPR : Primrec fun x : Nat=>x.unpair.1 := Primrec.nat_iff.mpr Nat.Primrec.left
theorem rightPR : Primrec fun x : Nat=>x.unpair.2 := Primrec.nat_iff.mpr Nat.Primrec.right

def binaryHelper (f : Nat→Nat→Nat) (h : Primrec₂ f) : Machine :=
  helper (fun x=>f x.unpair.1 x.unpair.2) (h.comp leftPR rightPR)
theorem binaryHelperEval (f : Nat→Nat→Nat) (h : Primrec₂ f) (a b : Nat) :
    eval (binaryHelper f h) (Nat.pair a b)=Part.some (f a b) := by
  unfold binaryHelper
  rw [helperEval,Nat.unpair_pair]

def tripleHelper (f : Nat→Nat→Nat→Nat) (h : Primrec fun a : Nat × Nat × Nat=>f a.1 a.2.1 a.2.2) : Machine :=
  helper (fun x=>f x.unpair.1 x.unpair.2.unpair.1 x.unpair.2.unpair.2)
    (h.comp (Primrec.pair leftPR (Primrec.pair (leftPR.comp rightPR) (rightPR.comp rightPR))))
theorem tripleHelperEval (f : Nat→Nat→Nat→Nat)
    (h : Primrec fun a : Nat × Nat × Nat=>f a.1 a.2.1 a.2.2) (a b c : Nat) :
    eval (tripleHelper f h) (Nat.pair a (Nat.pair b c))=Part.some (f a b c) := by
  unfold tripleHelper
  rw [helperEval,Nat.unpair_pair,Nat.unpair_pair]

def andMachine : Machine := binaryHelper andCode andCodePR
def andPair (f g : Machine) : Machine := .comp andMachine (.pair f g)
theorem andPairEval {f g : Machine} {x a b : Nat}
    (hf : eval f x=Part.some a) (hg : eval g x=Part.some b) :
    eval (andPair f g) x=Part.some (andCode a b) :=
  evalComp (evalPair hf hg) (binaryHelperEval andCode andCodePR a b)
theorem andPairPR : Primrec₂ andPair :=
  primrec₂_comp.comp (Primrec.const _) primrec₂_pair

def argMachine (m i : Nat) (c : Machine) :=
  Nat.Partrec.Code.comp c (curry (curry (tripleHelper argumentEnv argumentEnvPR) m) i)

theorem argMachineEval (m i : Nat) (c : Machine) (x a : Nat)
    (h : eval c (argumentEnv m i x)=Part.some a) :
    eval (argMachine m i c) x=Part.some a := by
  apply evalComp _ h
  rw [eval_curry,eval_curry]
  exact tripleHelperEval _ _ _ _ _

theorem argMachinePR : Primrec (fun a : Nat × Nat × Machine=>argMachine a.1 a.2.1 a.2.2) :=
  primrec₂_comp.comp (Primrec.snd.comp Primrec.snd)
    (primrec₂_curry.comp (primrec₂_curry.comp (Primrec.const _) Primrec.fst) (Primrec.fst.comp Primrec.snd))

def conjunctionMachine (m : Nat) (gs : List Machine) : Machine :=
  ((List.range gs.length).map fun i=>argMachine m i (gs.getD i .zero)).foldr andPair (.const (form Fm.truth))

theorem conjunctionMachinePR : Primrec₂ conjunctionMachine := by
  unfold conjunctionMachine
  exact Primrec.list_foldr
    (Primrec.list_map (Primrec.list_range.comp (Primrec.list_length.comp Primrec.snd))
      (Primrec.to₂ (argMachinePR.comp (Primrec.pair (Primrec.fst.comp Primrec.fst)
        (Primrec.pair Primrec.snd ((Primrec.list_getD .zero).comp (Primrec.snd.comp Primrec.fst) Primrec.snd))))))
    (Primrec.const _) (Primrec.to₂ (andPairPR.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)))

theorem conjunctionFoldEval (gs : List Machine) (fs : List Nat) (x : Nat)
    (h : List.Forall₂ (fun c f=>eval c x=Part.some f) gs fs) :
    eval (gs.foldr andPair (.const (form Fm.truth))) x=
      Part.some (fs.foldr andCode (form Fm.truth)) := by
  induction h with
  | nil => exact eval_const _ _
  | cons h t ih => exact andPairEval h ih

theorem conjunctionFoldFormula {n : Nat} (f : Fin n→Fm) :
    (List.ofFn fun i=>form (f i)).foldr andCode (form Fm.truth)=form (Formula.conjunction n f) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.ofFn_succ,List.foldr_cons,ih]
    rfl

theorem conjunctionMachineEval {n m : Nat} (gs : Fin n→Machine) (fs : Fin n→Fm) (x : Nat)
    (h : ∀ i : Fin n, eval (gs i) (argumentEnv m i.val x)=Part.some (form (fs i))) :
    eval (conjunctionMachine m (List.ofFn gs)) x=Part.some (form (Formula.conjunction n fs)) := by
  rw [conjunctionMachine,List.length_ofFn]
  have e : (List.range n).map (fun i=>argMachine m i ((List.ofFn gs).getD i .zero))=
      List.ofFn (fun i=>argMachine m i.val (gs i)) := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      have h' : i<n := by simpa using hj
      simp [List.getD,h']
  rw [e,←conjunctionFoldFormula]
  apply conjunctionFoldEval
  have aux {k : Nat} (gs : Fin k→Machine) (fs : Fin k→Nat)
      (e : ∀ i, eval (gs i) x=Part.some (fs i)) :
      List.Forall₂ (fun c f=>eval c x=Part.some f) (List.ofFn gs) (List.ofFn fs) := by
    induction k with
    | zero => exact .nil
    | succ k ih =>
      rw [List.ofFn_succ,List.ofFn_succ]
      exact .cons (e 0) (ih _ _ (fun i=>e i.succ))
  exact aux _ _ (fun i=>argMachineEval _ _ _ _ _ (h i))

def compMachine (m : Nat) (f : Machine) (gs : List Machine) : Machine :=
  .comp (curry (binaryHelper wrapEx wrapExPR) m)
    (andPair (conjunctionMachine m gs) (.comp f (curry (binaryHelper functionEnv functionEnvPR) m)))

theorem compMachinePR : Primrec (fun a : Nat × Machine × List Machine=>compMachine a.1 a.2.1 a.2.2) :=
  primrec₂_comp.comp (primrec₂_curry.comp (Primrec.const _) Primrec.fst)
    (andPairPR.comp (conjunctionMachinePR.comp Primrec.fst (Primrec.snd.comp Primrec.snd))
      (primrec₂_comp.comp (Primrec.fst.comp Primrec.snd)
        (primrec₂_curry.comp (Primrec.const _) Primrec.fst)))

attribute [local irreducible] recPart
def recHelper : Machine :=
  helper (fun x=>recPart x.unpair.1 x.unpair.2.unpair.1 x.unpair.2.unpair.2.unpair.1 x.unpair.2.unpair.2.unpair.2)
    (recPartPR.comp (Primrec.pair leftPR (Primrec.pair (leftPR.comp rightPR)
      (Primrec.pair (leftPR.comp (rightPR.comp rightPR)) (rightPR.comp (rightPR.comp rightPR))))))

theorem rootTokenPR : Primrec (fun e=> (args e).getD 0 0) :=
  (Primrec.list_getD 0).comp argsPR (Primrec.const 0)

def recMachine (b f : Machine) : Machine :=
  .comp recHelper (.pair (.comp b (helper baseEnv baseEnvPR))
    (.pair (.comp f (helper stepEnv stepEnvPR))
      (.pair (helper (fun e=> (args e).getD 0 0) rootTokenPR) (helper out outPR))))

theorem recMachinePR : Primrec₂ recMachine :=
  primrec₂_comp.comp (Primrec.const _) (primrec₂_pair.comp
    (primrec₂_comp.comp Primrec.fst (Primrec.const _))
    (primrec₂_pair.comp (primrec₂_comp.comp Primrec.snd (Primrec.const _)) (Primrec.const _)))

def formulaOps : FoldOps Machine where
  zero := helper baseZero baseZeroPR
  succ := helper baseSucc baseSuccPR
  proj := fun i=>curry (binaryHelper baseProj baseProjPR) i
  comp := compMachine
  recN := recMachine

def compile (pCode : Nat) : Machine := formulaOps.fold pCode
theorem compilePR : Primrec compile :=
  FoldOps.foldPrim _ (primrec₂_curry.comp (Primrec.const _) Primrec.id) compMachinePR recMachinePR

#print axioms compilePR
#print axioms conjunctionMachineEval
end
end NativeQuery.FormulaMachine
