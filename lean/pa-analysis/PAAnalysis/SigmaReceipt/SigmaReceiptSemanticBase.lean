import PAAnalysis.SigmaReceipt.SigmaReceiptCode
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.NumericSyntax.SigmaReceipt
open Aperture.Code Aperture.Bridge Aperture.Batch Aperture.KB
open Aperture.Code.BoundedReceiptGuard SigmaWitness BeeperPA.CutElim PALogic.PATrace

def modeN (r : Nat) : Nat := (decode (decode r).2).1
def formN (r : Nat) : Nat := (decode (decode (decode r).2).2).1
def envN (r : Nat) : Nat := (decode (decode (decode (decode r).2).2).2).1
@[simp] theorem modeEval (q : E) (r : Nat) : unary (mode q) r=modeN (unary q r) := by simp [mode,modeN]
@[simp] theorem formEval (q : E) (r : Nat) : unary (form q) r=formN (unary q r) := by simp [form,formN]
@[simp] theorem envEval (q : E) (r : Nat) : unary (env q) r=envN (unary q r) := by simp [env,envN]
@[simp] theorem termHeightEval (q : E) (r : Nat) : unary (one termHeightPR q) r=unary termHeightPR (unary q r) := runOne _ _ _
@[simp] theorem valueEval (a e : E) (r : Nat) : unary (value a e) r=test termEvalPR (unary a r) (unary e r) := runTwo _ _ _ _
@[simp] theorem varEval (a x : E) (r : Nat) : unary (two varPR a x) r=test varPR (unary a r) (unary x r) := runTwo _ _ _ _

theorem evalRaw (t : Term) (e : Nat) : test termEvalPR (termCode t) e=t.eval (termEnv (unpack e)) := by
  rw [←pack_unpack e,termEvalExact,unpack_pack]

theorem varAbsent (t : Term) (x : Nat) : test varPR (termCode t) x=0 ↔ x∉t.vars := by
  rw [varExact]
  change (if x∈t.vars then 1 else 0)=0 ↔ _
  by_cases h:x∈t.vars <;> simp [h]

theorem formCodeInj {p q : Form} (h : formCode p=formCode q) : p=q := by
  have hh : formHeight p=formHeight q := by rw [←formHeightExact,←formHeightExact,h]
  have hc : encodeFormula p=encodeFormula q := by simp [encodeFormula,h,hh]
  have hd := congrArg decodeFormula hc
  simpa using hd

def Good (r : Nat) : Prop := ∃ b : Body, formCode b.form=formN r ∧
  (modeN r=1 → b.form.holds (termEnv (unpack (envN r))))

end PALogic.Spec.PA.NumericSyntax.SigmaReceipt
