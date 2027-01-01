import OrdinalAnalysisAdaptersPAClockReflection436.MacroEntryRank
set_option autoImplicit false
set_option warningAsError true
namespace PALogic.Spec.PA.Signed.NormalizedMacro
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.Identity
open PALogic.Spec.PA.Signed.MacroPrefix
open PALogic.Spec.PA.Signed.MacroPrefix.RawFamily
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable
/-- Unary proper rules do not use a supplied branch numeral. We
canonicalize just these inputs before applying the existing verified
normal macro transition, leaving the actual universal and binary
branch numerals unchanged. -/
def canonicalReplyPR (f:RawFamily):PR 2:=
  let t:=one first (rulePR f)
  eqIf t (constant 2) .zero (eqIf t (constant 5) .zero (.proj 1))
def canonicalReply (f:RawFamily)(s i:M):M:=at2 (canonicalReplyPR f) s i
theorem canonicalReplyExact (f:RawFamily)(s i:M):canonicalReply f s i=
    if tagM f s i=lit 2∨tagM f s i=lit 5 then Z else i:=by
  unfold canonicalReply canonicalReplyPR at2
  simp only [eqIfE',oneE,fE,constE,Equations.zero,Equations.proj]
  change (if tagM f s i=lit 2 then Z else if tagM f s i=lit 5 then Z else i)=_
  by_cases h:tagM f s i=lit 2 <;> by_cases t:tagM f s i=lit 5 <;> simp [h,t]

theorem canonicalReplyUnary (f:RawFamily)(s i:M)(h:tagM f s i=lit 2∨tagM f s i=lit 5):canonicalReply f s i=Z:=by
  rw [canonicalReplyExact,ite_eq_left h]
theorem canonicalReplyOther (f:RawFamily)(s i:M)(h:tagM f s i≠lit 2)(j:tagM f s i≠lit 5):canonicalReply f s i=i:=by
  rw [canonicalReplyExact,ite_eq_right (fun t=>t.elim h j)]
theorem canonicalReplyBound (f:RawFamily)(s i:M):canonicalReply f s i≤ₚi:=by
  rw [canonicalReplyExact];split;exact leZ _;exact leR _
theorem canonicalTag (m:SourceMacro)(s i:M)(h:Valid m.rawFamily s):
    tagM m.rawFamily s (canonicalReply m.rawFamily s i)=tagM m.rawFamily s i:=
  tagStable m.rawFamily m.stable s _ _ h

theorem canonicalUnaryStable (m:SourceMacro)(s i j:M)(h:Valid m.rawFamily s)
    (t:tagM m.rawFamily s i=lit 2∨tagM m.rawFamily s i=lit 5):
    canonicalReply m.rawFamily s i=canonicalReply m.rawFamily s j:=by
  have st:=tagStable m.rawFamily m.stable s i j h
  rw [canonicalReplyUnary _ _ _ t,canonicalReplyUnary _ _ _ (st ▸ t)]
#print axioms canonicalReplyExact
#print axioms canonicalUnaryStable
end PALogic.Spec.PA.Signed.NormalizedMacro
