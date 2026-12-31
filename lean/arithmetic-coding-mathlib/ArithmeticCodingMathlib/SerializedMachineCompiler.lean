import ArithmeticCodingMathlib.SerialPRFold
import ArithmeticCodingMathlib.LiteralRecursiveMachine

/-! A primitive-recursive compiler from numerical literal PR syntax
to machine codes, not merely a compiler on Lean's indexed AST. -/
namespace Aperture.ComputabilityBridge
open Bridge Aperture.Graded.PrimitiveDescent.Index
open Nat.Partrec.Code

def projectNat : Nat→Machine
  | 0 => .left
  | n+1 => .comp (projectNat n) .right

def packListCode : List Machine→Machine
  | []=>.zero
  | c::cs=>.pair c (packListCode cs)

theorem projectNatPR : Primrec projectNat := by
  have h := Primrec.nat_rec (Primrec.const (α:=Unit) Nat.Partrec.Code.left)
    (Primrec.to₂ (primrec₂_comp.comp (Primrec.snd.comp Primrec.snd) (Primrec.const .right)))
  apply (h.comp (Primrec.const ()) Primrec.id).of_eq
  intro n
  induction n <;> simp_all [projectNat]
theorem packListCodePR : Primrec packListCode := by
  have h := Primrec.list_foldr (Primrec.id : Primrec (id : List Machine→List Machine))
    (Primrec.const Nat.Partrec.Code.zero) (Primrec.to₂ (primrec₂_pair.comp
      (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)))
  apply h.of_eq
  intro l
  induction l <;> simp_all [packListCode]

def machineOps : FoldOps Machine where
  zero := .zero
  succ := .comp .succ .left
  proj := projectNat
  comp := fun _ f xs=>.comp f (packListCode xs)
  recN := fun b f=>.comp (.prec b (.comp f stepInput)) (.pair .right .left)

def serializedCompile : Nat→Machine := machineOps.fold

theorem serializedCompilePR : Primrec serializedCompile := by
  apply FoldOps.foldPrim
  · exact projectNatPR
  · exact primrec₂_comp.comp (Primrec.fst.comp Primrec.snd)
      (packListCodePR.comp (Primrec.snd.comp Primrec.snd))
  · exact primrec₂_comp.comp₂
      (primrec₂_prec.comp₂ Primrec₂.left (primrec₂_comp.comp₂ Primrec₂.right (Primrec₂.const _)))
      (Primrec₂.const _)

theorem projectionNatEq {n : Nat} (i : Fin n) : projectNat i.val=projection n i := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    refine Fin.cases rfl (fun j=>?_) i
    change Nat.Partrec.Code.comp (projectNat j.val) .right=_
    rw [ih j]
    rfl

theorem packListCodeEq {n : Nat} (f : Fin n→Machine) :
    packListCode (List.ofFn f)=packCode n f := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [List.ofFn_succ,packListCode,packCode,ih]

theorem serializedCompileExact {n : Nat} (p : PR n) :
    serializedCompile (serial p)=literalCompile p := by
  rw [serializedCompile,FoldOps.fold_serial]
  induction p with
  | zero | succ => rfl
  | proj i => exact projectionNatEq i
  | comp f xs hf hx =>
    change Nat.Partrec.Code.comp (machineOps.direct f)
      (packListCode (List.ofFn fun i=>machineOps.direct (xs i)))=_
    rw [hf,packListCodeEq]
    congr 1
    exact congrArg (packCode _) (funext hx)
  | recN b f hb hf =>
    change Nat.Partrec.Code.comp (.prec (machineOps.direct b)
      (.comp (machineOps.direct f) stepInput)) (.pair .right .left)=_
    rw [hb,hf]
    rfl

theorem serializedCompileEval {n : Nat} (p : PR n) (v : Fin n→Nat) :
    eval (serializedCompile (serial p)) (packArgs n v)=Part.some (p.eval v) := by
  rw [serializedCompileExact]
  exact compileEval p v

#print axioms serializedCompilePR
#print axioms serializedCompileExact
#print axioms serializedCompileEval
end Aperture.ComputabilityBridge
