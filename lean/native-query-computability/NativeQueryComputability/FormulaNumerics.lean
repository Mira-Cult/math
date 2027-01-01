import NativeQueryComputability.GoalEnvelope
import ArithmeticCodingMathlib.SerialPRFold
import ArithmeticCodingMathlib.LiteralRecursiveMachine

/-! Numerical operations for the exact representation formula compiler.
A token zero denotes the numeral one; successor tokens encode variables.
The closure of these tokens under every environment change used by
the representation compiler avoids a general term-substitution engine. -/
namespace NativeQuery.FormulaNumerics
open Aperture Aperture.Batch Aperture.KB Aperture.Bridge
open Aperture.Graded.PrimitiveDescent.Walk (form num)
open Aperture.ComputabilityBridge
open Nat.Partrec.Code
open Z3Source

def token : Nat→NumTm
  | 0=>.succ .zero
  | n+1=>.var n

def shiftToken (m t : Nat) : Nat := if t=0 then 0 else t+m
theorem tokenShift (m t : Nat) : token (shiftToken m t)=Formula.shift m (token t) := by
  induction m with
  | zero => cases t <;> rfl
  | succ m ih =>
    rw [Formula.shift,←ih]
    cases t with
    | zero => rfl
    | succ t =>
      simp [shiftToken,token]
      rw [show t+1+m=(t+m)+1 by omega]
      rfl

def tokenCode (t : Nat) : Nat := if t=0 then num (.succ .zero) else encode 0 (t-1)
theorem tokenCode_eq (t : Nat) : tokenCode t=num (token t) := by cases t <;> rfl

def eqCode (t u : Nat) : Nat := encode 1 (encode 0 (encode (encode 0 t) (encode 0 u)))
theorem eqCode_eq (t u : NumTm) : eqCode (num t) (num u)=form (Fm.eqN t u) := rfl

def exprAdd (t u : Nat) := encode 3 (encode t u)
def exprMul (t u : Nat) := encode 4 (encode t u)
def exprSucc (t : Nat) := encode 2 t
def graphCode (t u : Nat) := encode 2 (encode 0 (encode (encode 0 (exprAdd (exprMul (exprAdd t u) (exprAdd t u)) t)) (encode 1 0)))
theorem graphCode_eq (t u : NumTm) : graphCode (num t) (num u)=form (graph t u) := rfl

def allCode (s f : Nat) := encode 7 (encode s f)
def exCode (f : Nat) := encode 8 (encode 0 f)
def andCode (f g : Nat) := encode 5 (encode f g)
def impCode (f g : Nat) := encode 4 (encode f g)

def basePart (b : Nat) :=
  allCode 0 (impCode b (form (graph .zero (.var 0))))
def stepPart (f : Nat) :=
  allCode 0 (allCode 0 (allCode 0 (impCode (andCode (form (graph (.var 2) (.var 1))) f)
    (form (graph (.succ (.var 2)) (.var 0))))))
def recPart (b f x y : Nat) :=
  allCode 1 (impCode (andCode (basePart b) (stepPart f)) (graphCode (tokenCode x) (tokenCode y)))

def env (xs : List Nat) (y : Nat) : Nat := Nat.pair (pack xs) y
def args (e : Nat) : List Nat := unpack (Nat.unpair e).1
def out (e : Nat) : Nat := (Nat.unpair e).2
theorem argsEnv (xs : List Nat) (y : Nat) : args (env xs y)=xs := by simp [args,env,Nat.unpair_pair,unpack_pack]
theorem outEnv (xs : List Nat) (y : Nat) : out (env xs y)=y := by simp [out,env,Nat.unpair_pair]

def argumentEnv (m i e : Nat) := env ((args e).map (shiftToken m)) (i+1)
def functionEnv (m e : Nat) := env ((List.range m).map Nat.succ) (shiftToken m (out e))
def baseEnv (e : Nat) := env ((args e).tail.map (shiftToken 1)) 1
def stepEnv (e : Nat) := env (2::3::(args e).tail.map (shiftToken 3)) 1

def baseZero (e : Nat) := eqCode (tokenCode (out e)) (num NumTm.zero)
def baseSucc (e : Nat) := eqCode (tokenCode (out e)) (exprSucc (tokenCode ((args e).getD 0 0)))
def baseProj (i e : Nat) := eqCode (tokenCode (out e)) (tokenCode ((args e).getD i 0))

def wrapEx : Nat→Nat→Nat
  | 0,f=>f
  | n+1,f=>wrapEx n (exCode f)
theorem wrapEx_eq (n : Nat) (f : Fm) : wrapEx n (form f)=form (Formula.exVec n f) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => exact ih (.ex .nat f)

theorem shiftTokenPR : Primrec₂ shiftToken :=
  Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const 0)) (Primrec.const 0)
    (Primrec.nat_add.comp Primrec.snd Primrec.fst)
theorem tokenCodePR : Primrec tokenCode :=
  Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 0)) (Primrec.const _)
    (pairPrim.comp (Primrec.const _) (Primrec.nat_sub.comp Primrec.id (Primrec.const 1)))

theorem envPR : Primrec₂ env := Primrec₂.natPair.comp (packPrim.comp Primrec.fst) Primrec.snd
theorem argsPR : Primrec args := unpackPrim.comp (Primrec.nat_iff.mpr Nat.Primrec.left)
theorem outPR : Primrec out := Primrec.nat_iff.mpr Nat.Primrec.right

theorem baseZeroPR : Primrec baseZero := by
  unfold baseZero eqCode
  repeat' first | apply pairPrim.comp | exact Primrec.const _ | exact tokenCodePR.comp outPR

theorem baseSuccPR : Primrec baseSucc := by
  unfold baseSucc eqCode exprSucc
  repeat' first
    | apply pairPrim.comp
    | exact Primrec.const _
    | exact tokenCodePR.comp outPR
    | exact tokenCodePR.comp ((Primrec.list_getD 0).comp argsPR (Primrec.const 0))

theorem baseProjPR : Primrec₂ baseProj := by
  apply Primrec₂.mk
  unfold baseProj eqCode
  repeat' first
    | apply pairPrim.comp
    | exact Primrec.const _
    | exact tokenCodePR.comp (outPR.comp Primrec.snd)
    | exact tokenCodePR.comp ((Primrec.list_getD 0).comp (argsPR.comp Primrec.snd) Primrec.fst)

theorem argumentEnvPR : Primrec (fun a : Nat × Nat × Nat=>argumentEnv a.1 a.2.1 a.2.2) :=
  envPR.comp (Primrec.list_map (argsPR.comp (Primrec.snd.comp Primrec.snd))
    (Primrec.to₂ (shiftTokenPR.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)))
    (Primrec.succ.comp (Primrec.fst.comp Primrec.snd))

theorem functionEnvPR : Primrec₂ functionEnv :=
  envPR.comp (Primrec.list_map (Primrec.list_range.comp Primrec.fst)
    (Primrec.to₂ (Primrec.succ.comp Primrec.snd)))
    (shiftTokenPR.comp Primrec.fst (outPR.comp Primrec.snd))

theorem baseEnvPR : Primrec baseEnv :=
  envPR.comp (Primrec.list_map (Primrec.list_tail.comp argsPR)
    (Primrec.to₂ (shiftTokenPR.comp (Primrec.const 1) Primrec.snd))) (Primrec.const 1)
theorem stepEnvPR : Primrec stepEnv :=
  envPR.comp (Primrec.list_cons.comp (Primrec.const 2)
    (Primrec.list_cons.comp (Primrec.const 3)
      (Primrec.list_map (Primrec.list_tail.comp argsPR)
        (Primrec.to₂ (shiftTokenPR.comp (Primrec.const 3) Primrec.snd))))) (Primrec.const 1)
theorem andCodePR : Primrec₂ andCode :=
  pairPrim.comp (Primrec.const _) (pairPrim.comp Primrec.fst Primrec.snd)
theorem impCodePR : Primrec₂ impCode :=
  pairPrim.comp (Primrec.const _) (pairPrim.comp Primrec.fst Primrec.snd)
theorem allCodePR : Primrec₂ allCode :=
  pairPrim.comp (Primrec.const _) (pairPrim.comp Primrec.fst Primrec.snd)
theorem exCodePR : Primrec exCode :=
  pairPrim.comp (Primrec.const _) (pairPrim.comp (Primrec.const _) Primrec.id)
theorem graphCodePR : Primrec₂ graphCode := by
  apply Primrec₂.mk
  unfold graphCode exprAdd exprMul
  repeat' first | apply pairPrim.comp | exact Primrec.const _ | exact Primrec.fst | exact Primrec.snd
theorem recPartPR : Primrec (fun a : Nat × Nat × Nat × Nat=>recPart a.1 a.2.1 a.2.2.1 a.2.2.2) := by
  have b : Primrec (fun a : Nat × Nat × Nat × Nat=>basePart a.1) :=
    allCodePR.comp (Primrec.const 0) (impCodePR.comp Primrec.fst (Primrec.const _))
  have f : Primrec (fun a : Nat × Nat × Nat × Nat=>stepPart a.2.1) :=
    allCodePR.comp (Primrec.const 0) (allCodePR.comp (Primrec.const 0)
      (allCodePR.comp (Primrec.const 0) (impCodePR.comp
      (andCodePR.comp (Primrec.const _) (Primrec.fst.comp Primrec.snd)) (Primrec.const _))))
  exact allCodePR.comp (Primrec.const 1) (impCodePR.comp (andCodePR.comp b f)
    (graphCodePR.comp (tokenCodePR.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
      (tokenCodePR.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))))

theorem wrapExPR : Primrec₂ wrapEx := by
  have h := Primrec.nat_rec (Primrec.id : Primrec (id : Nat→Nat))
    (Primrec.to₂ (exCodePR.comp (Primrec.snd.comp Primrec.snd)))
  apply (h.comp Primrec.snd Primrec.fst).of_eq
  intro a
  have e (n f : Nat) : wrapEx n (exCode f)=exCode (wrapEx n f) := by
    induction n generalizing f with
    | zero => rfl
    | succ n ih => exact ih (exCode f)
  induction a.1 with
  | zero => rfl
  | succ n ih => simpa [wrapEx,e] using congrArg exCode ih

#print axioms argumentEnvPR
#print axioms stepEnvPR
#print axioms recPartPR
#print axioms wrapExPR
#print axioms tokenShift
#print axioms graphCode_eq
#print axioms baseProjPR
end NativeQuery.FormulaNumerics
