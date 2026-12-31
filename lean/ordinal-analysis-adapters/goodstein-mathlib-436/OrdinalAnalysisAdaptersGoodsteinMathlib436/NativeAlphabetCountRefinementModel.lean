import OrdinalAnalysisAdaptersGoodsteinMathlib436.NativeAlphabetMinimumModel

set_option autoImplicit false
set_option warningAsError true
namespace OrdinalProperties.Goodstein.Model
open Aperture Bridge Code Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open scoped Aperture.PRA.Packed
open BeeperPA.Ordinal.Coding.Model
variable {M:Type}[Ops M][Aperture.PRA.Model M]
attribute [local instance] Classical.propDecidable

theorem emptyRefinementImpossible (j k p e q a m:M)
    (qc:ClassCore j k p e q)(ac:ClassCore j k p e a)
    (ql:drop k q≠Z)(qe:head (drop k q)=e)(mq:m=leadCount (drop k q) e)
    (amin:m≤ₚleadCount (drop k a) e)(empty:drop (k⊕ₚm) q=Z)
    (lt:lessM a q=O):False:=by
  have pre:=prefixTrans _ _ _ _ ac.2.1 (prefixSymm _ _ _ qc.2.1)
  have cmp:lessM (drop k a) (drop k q)=O:=(prefixCut _ _ _ pre).symm ▸ lt
  have ma:m=leadCount (drop k a) e:=by
    rcases ltOrEq amin with l|eq
    · have rev:=shorterLeadLess (drop k q) (drop k a) e j (domainDrop _ _ _ qc.1) ql qe (mq ▸ l)
      have bot:=lessTrans _ _ _ cmp rev
      rw [lessIrreflexive] at bot;exact False.elim (Equations.nz _ bot.symm)
    · exact eq
  have pr:=prefixRefinement k m a q e pre (ma ▸ leR _) (mq ▸ leR _)
  rw [prefixCut _ _ _ pr,empty,lessZeroRight] at lt
  exact Equations.nz _ lt.symm

theorem countRefinementHeadLess (j k p e q m:M)(qc:ClassCore j k p e q)
    (ql:drop k q≠Z)(qe:head (drop k q)=e)(mq:m=leadCount (drop k q) e)
    (live:drop (k⊕ₚm) q≠Z):lessM (head (drop (k⊕ₚm) q)) e=O:=by
  have h:=leadingEndLess (drop k q) j (domainDrop _ _ _ qc.1) ql
    (by rw [qe,←mq,←dropPlus];exact live)
  rw [qe,←mq,←dropPlus] at h
  exact h
theorem positiveLeadCount (k e a m:M)(live:drop k a≠Z)(head:head (drop k a)=e)
    (count:leadCount (drop k a) e=m):m≠Z:=by
  rw [←count,←head]
  exact leadCountPositive _ live

#print axioms emptyRefinementImpossible
#print axioms countRefinementHeadLess
#print axioms positiveLeadCount
end OrdinalProperties.Goodstein.Model
