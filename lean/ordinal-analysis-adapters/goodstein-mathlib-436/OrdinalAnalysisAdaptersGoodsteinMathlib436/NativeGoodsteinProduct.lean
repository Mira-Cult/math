import OrdinalAnalysisAdaptersGoodsteinMathlib436.NativeGoodsteinDivision
set_option autoImplicit false
set_option warningAsError true
namespace Aperture.PRA.Packed
open Bridge Code Rows
open scoped Aperture.PRA.Packed
open L2Logic.CodedOmega.Literal.L2Transfer.ArithLaws
variable {M:Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable

theorem mulMOneLeft (a:M):timesM O a=a:=by rw [show (O:M)=S Z from rfl,timesMSucc,timesMZero,addZero]
theorem mulMOneRight (a:M):timesM a O=a:=by rw [show (O:M)=S Z from rfl,timesMSuccRight,timesMZeroRight,addZero]

theorem mulMComm (a b:M):timesM a b=timesM b a:=by
  refine Model.induction (fun i=>timesM i b=timesM b i) (by unfold timesM;pra_matrix) ?_ ?_ a
  · rw [timesMZero,timesMZeroRight]
  · intro i ih;rw [timesMSucc,timesMSuccRight,ih]

theorem mulMAddRight (a b c:M):timesM a (b⊕ₚc)=timesM a b⊕ₚtimesM a c:=by
  refine Model.induction (fun i=>timesM a (b⊕ₚi)=timesM a b⊕ₚtimesM a i) (by unfold timesM;pra_matrix) ?_ ?_ c
  · rw [addZ,timesMZeroRight,addZ]
  · intro i ih;rw [addS,timesMSuccRight,ih,timesMSuccRight,addAssoc]

theorem mulMAddLeft (a b c:M):timesM (a⊕ₚb) c=timesM a c⊕ₚtimesM b c:=by
  rw [mulMComm (a⊕ₚb),mulMAddRight,mulMComm c a,mulMComm c b]

theorem mulMAssoc (a b c:M):timesM (timesM a b) c=timesM a (timesM b c):=by
  refine Model.induction (fun i=>timesM (timesM i b) c=timesM i (timesM b c)) (by unfold timesM;pra_matrix) ?_ ?_ a
  · rw [timesMZero,timesMZero,timesMZero]
  · intro i ih;rw [timesMSucc,mulMAddLeft,ih,timesMSucc]

theorem mulMLe (a b c:M) (h:a≤ₚb):timesM a c≤ₚtimesM b c:=by
  have e:=invSub _ _ h
  conv => rhs;rw [←e,mulMAddLeft]
  exact leParts _ _

theorem mulMLt (a b c:M) (h:a<ₚb) (nz:c≠Z):timesM a c<ₚtimesM b c:=by
  have q:=mulMLe (S a) b c h
  rw [timesMSucc] at q
  have p:S (timesM a c)≤ₚtimesM a c⊕ₚc:=by
    rw [←pos nz,addS];exact leSucc (leParts _ _)
  exact leTrans p q

theorem mulMPositive (a b:M)(ha:a≠Z)(hb:b≠Z):timesM a b≠Z:=by
  have h:Z<ₚa:=by rw [←pos ha];exact leSucc (leZ _)
  have q:=mulMLt Z a b h hb
  rw [timesMZero] at q
  intro e;rw [e] at q;exact notLT _ q

theorem quotientUnique (a b q r:M) (nz:b≠Z) (bound:r<ₚb)
    (eq:timesM q b⊕ₚr=a):quotM a b=q:=by
  have rb:=remBound a b nz
  have both:= (quotRem a b).trans eq.symm
  have sep (x y u v:M) (xy:x<ₚy) (ub:u<ₚb) :
      timesM x b⊕ₚu<ₚtimesM y b⊕ₚv:=by
    have h:S (timesM x b⊕ₚu)≤ₚtimesM (S x) b:=by
      rw [timesMSucc,←addS]
      exact leAddLeft _ ub
    exact leTrans (leTrans h (mulMLe (S x) y b xy)) (leParts _ _)
  rcases leOrLt (quotM a b) q with le|gt
  · rcases ltOrEq le with lt|he
    · have bad:=sep (quotM a b) q (remM a b) r lt rb
      rw [both] at bad
      exact False.elim (notLT _ bad)
    · exact he
  · have bad:=sep q (quotM a b) r (remM a b) gt bound
    rw [←both] at bad
    exact False.elim (notLT _ bad)

theorem remainderUnique (a b q r:M) (nz:b≠Z) (bound:r<ₚb)
    (eq:timesM q b⊕ₚr=a):remM a b=r:=by
  have qq:=quotientUnique a b q r nz bound eq
  have both:timesM q b⊕ₚremM a b=timesM q b⊕ₚr:=by rw [←qq,quotRem,qq,eq]
  simpa only [cancelLeft] using congrArg (fun x=>x⊖ₚtimesM q b) both

#print axioms mulMAssoc
#print axioms quotientUnique
#print axioms remainderUnique
end Aperture.PRA.Packed
