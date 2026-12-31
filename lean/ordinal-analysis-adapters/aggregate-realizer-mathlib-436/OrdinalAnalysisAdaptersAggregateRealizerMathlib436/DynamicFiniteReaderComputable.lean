import NativeQueryComputability.RawSyntaxTasks
import DynamicFiniteReaderCore
set_option autoImplicit false
set_option maxHeartbeats 250000
set_option maxRecDepth 10000
namespace NativeQuery.DynamicFiniteReader
open NativeLongAsk Aperture.Bridge
open NativeQuery.NativeSelectedSemantics NativeQuery.NativeSyntaxPrimcodable NativeQuery.NativeRawShifts
open scoped NativeQuery.NativeSyntaxPrimcodable
theorem askPrim : Primrec Term.ask :=
  Primrec.encode_iff.mp ((NativeQuery.NativeSyntaxNumbers.forkPRProof.comp Primrec.encode (Primrec.const 10)).of_eq
    fun t=>(NativeLongAsk.termCode_ask t).symm)

/-- Recursive substitution in a fixed syntax tree; the parameter can produce any recursively computable variable images. -/
theorem fixedSubComp {α : Type} [Primcodable α] (t : Term) (s : α→Nat→Term)
    (h : ∀ i,Computable (fun x=>s x i)) : Computable (fun x=>t.sub (s x)) := by
  induction t generalizing s with
  | var i => exact h i
  | lam a b ih =>
    apply termLamPR.to_comp.comp (Computable.const a)
    apply ih
    intro i
    cases i with
    | zero => exact Computable.const (Term.var 0)
    | succ i => exact weakenComputable.comp (h i)
  | app f a ihf iha => exact termAppPR.to_comp.comp (ihf s h) (iha s h)
  | gen k b ih =>
    apply termGenPR.to_comp.comp (Computable.const k)
    apply ih
    intro i
    exact tyWeakenComputable.comp (h i)
  | spec f a ih => exact termSpecPR.to_comp.comp (ih s h) (Computable.const a)
  | ask f ih => exact askPrim.to_comp.comp (ih s h)

def template (p : PR 2) : Term :=
  rawPR p (Fin.cases (.var 1) (Fin.cases (.var 0) Fin.elim0))
def install (c : Nat) : Nat→Term
  | 0=>.var 0
  | 1=>NativeLongAsk.numeral c
  | i+2=>.var i
theorem readerCountSub (p : PR 2) (c : Nat) :
    (template p).sub (install c)=readerCount p c := by
  rw [template,rawPRSub,readerCount]
  congr 1
  funext i
  refine Fin.cases ?_ (fun j=>Fin.cases ?_ (fun k=>k.elim0) j) i <;> rfl

theorem readerCountComputable (p : PR 2) : Computable (readerCount p) := by
  apply (fixedSubComp (template p) install ?_).of_eq (readerCountSub p)
  intro i
  cases i with
  | zero=>exact Computable.const (Term.var 0)
  | succ j=>cases j with
    | zero=>exact numeralPR.to_comp
    | succ j=>exact Computable.const (Term.var j)

theorem readerRawComputable (p : PR 2) : Computable (readerRaw p) := by
  unfold readerRaw repeatRaw
  exact askPrim.to_comp.comp (termLamPR.to_comp.comp (Computable.const _)
    (termAppPR.to_comp.comp (termAppPR.to_comp.comp (termAppPR.to_comp.comp
      (termSpecPR.to_comp.comp (readerCountComputable p) (Computable.const _))
      (Computable.const _)) (Computable.const _)) (Computable.const _)))

#print axioms fixedSubComp
#print axioms readerRawComputable
end NativeQuery.DynamicFiniteReader
