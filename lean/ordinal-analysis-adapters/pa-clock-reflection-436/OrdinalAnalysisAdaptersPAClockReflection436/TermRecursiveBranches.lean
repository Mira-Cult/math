import OrdinalAnalysisAdaptersPAClockReflection436.TermBranchProof
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 14000000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.Bridge Aperture.Code
open PALogic.Schematic.Numeric PALogic.PRRepresentation
open PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.Certificate.NumericalCheck.Model PALogic.Spec.PA.Certificate.NumericalCheck
open L2Logic.DirectGraph
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Aperture.PRA.Model M] {k:Nat}
attribute [local irreducible] graphTemplate directLawInstance

def succContextProof (d:GraphProofData succCtorPR)(cert:Nat)(o e g a child:PR k):PR k:=
  let t:=PR.comp succCtorPR (fun _=>a)
  let u:=canonT a
  let p:=graphValueCode succCtorPR o (fun _=>a)
  let q:=termGraph o a e u
  let r:=termGraph o t e (mkSucc u)
  let law:=directLawInstance succDirectBody cert o (args4 (numeralAt a) e u (numeralAt t))
  ctxLaw2 g p q r (weakenCode g p (d.compile k o (fun _=>a))) child law

theorem succContextProofValid (d:GraphProofData succCtorPR)(cert:Nat)(o e g a child:PR k)(v:Fin k→M)
    (hd:d.Valid)(hb:d.Bounded (eval o v))
    (hc:test checkedPR cert (encodeFormula (positionalLaw succDirectBody))=1)
    (hbound:lit (formCode (positionalLaw succDirectBody))<ₚeval o v)
    (he:LowTerm o e v)(hu:LowTerm o (canonT a) v)(hg:VForm (eval g v))
    (hchild:VProof (eval child v) (eval (termSourceGoal o a e g) v)):
    VProof (eval (succContextProof d cert o e g a child) v)
      (eval (mkImp g (termGraph o (PR.comp succCtorPR (fun _=>a)) e (mkSucc (canonT a)))) v):=by
  let t:=PR.comp succCtorPR (fun _=>a)
  let u:=canonT a
  let p:=graphValueCode succCtorPR o (fun _=>a)
  let q:=termGraph o a e u
  let r:=termGraph o t e (mkSucc u)
  let xs:=args4 (numeralAt a) e u (numeralAt t)
  let law:=directLawInstance succDirectBody cert o xs
  have hp:VForm (eval p v):=graphNumeralValid _ _ _ _ _
  have hq:=termGraphValid o a e u v he.1 hu.1
  have hr:=termGraphValid o t e (mkSucc u) v he.1 (validSucc _ _ hu.1)
  have hx:∀ j,LowTerm o (xs j) v:=by
    intro j;refine Fin.cases (lowNumeral _ _ _) (fun l=>Fin.cases he (fun q=>Fin.cases hu (fun _=>lowNumeral _ _ _) q) l) j
  have hl:=directLawInstanceValid succDirectBody cert o xs v hc hbound hx
  unfold xs at hl
  rw [succLawParity] at hl
  have hP:=weakenValid _ _ _ v hg hp (d.compileValid hd k o (fun _=>a) v hb)
  exact ctxLaw2Valid g p q r _ child law v hg hp hq hr hP hchild hl

def arithmeticTermProof (mul:Bool)(cert:Nat)(o u w:PR k):PR k:=
  positionalTermProof (arithmeticGraphBody mul) cert o (args2 u w)

theorem arithmeticTermProofValid (mul:Bool)(cert:Nat)(o u w:PR k)(v:Fin k→M)
    (hc:test checkedPR cert (encodeFormula (arithmeticGraphLaw mul))=1)
    (hb:lit (formCode (arithmeticGraphLaw mul))<ₚeval o v)
    (hu:LowTerm o u v)(hw:LowTerm o w v):
    VProof (eval (arithmeticTermProof mul cert o u w) v) (eval (arithmeticGraphTemplate mul o u w) v) := by
  let xs:=args2 u w
  have hx:∀i,LowTerm o (xs i) v:=by intro i;exact Fin.cases hu (fun _=>hw) i
  have h:=positionalTermProofValid (arithmeticGraphBody mul) cert o xs v hc (arithmeticGraphLawClosed mul) hb hx
  rw [arithmeticGraphTemplateEq _ _ _ _ (termPosEnvValid xs v (fun i=>(hx i).1))] at h
  have eq0:termPosEnv xs 0=u:=rfl
  have eq1:termPosEnv xs 1=w:=rfl
  rw [eq0,eq1] at h
  exact h

def binaryContextProof (mul:Bool)(d:GraphProofData (binaryCtorPR mul))(cert arithCert:Nat)
    (o e g a b childa childb:PR k):PR k:=
  let t:=PR.comp (binaryCtorPR mul) (args2 a b)
  let u:=canonT a
  let w:=canonT b
  let out:=arithmeticOutput mul u w
  let p:=graphValueCode (binaryCtorPR mul) o (args2 a b)
  let q:=termGraph o a e u
  let r:=termGraph o b e w
  let s:=arithmeticGraphTemplate mul o u w
  let z:=termGraph o t e out
  let law:=directLawInstance (binaryTermDirectBody mul) cert o
    (args7 (numeralAt a) (numeralAt b) e u w (numeralAt t) out)
  let hp:=weakenCode g p (d.compile k o (args2 a b))
  let hs:=weakenCode g s (arithmeticTermProof mul arithCert o u w)
  let hrs:=ctxAndProof g r s childb hs
  let hqrs:=ctxAndProof g q (mkAnd r s) childa hrs
  ctxLaw2 g p (mkAnd q (mkAnd r s)) z hp hqrs law

theorem binaryContextProofValid (mul:Bool)(d:GraphProofData (binaryCtorPR mul))(cert arithCert:Nat)
    (o e g a b childa childb:PR k)(v:Fin k→M)
    (hd:d.Valid)(hb:d.Bounded (eval o v))
    (hc:test checkedPR cert (encodeFormula (positionalLaw (binaryTermDirectBody mul)))=1)
    (hbound:lit (formCode (positionalLaw (binaryTermDirectBody mul)))<ₚeval o v)
    (ha:test checkedPR arithCert (encodeFormula (arithmeticGraphLaw mul))=1)
    (hab:lit (formCode (arithmeticGraphLaw mul))<ₚeval o v)
    (he:LowTerm o e v)(hu:LowTerm o (canonT a) v)(hw:LowTerm o (canonT b) v)(hg:VForm (eval g v))
    (hca:VProof (eval childa v) (eval (termSourceGoal o a e g) v))
    (hcb:VProof (eval childb v) (eval (termSourceGoal o b e g) v)):
    VProof (eval (binaryContextProof mul d cert arithCert o e g a b childa childb) v)
      (eval (mkImp g (termGraph o (PR.comp (binaryCtorPR mul) (args2 a b)) e
        (arithmeticOutput mul (canonT a) (canonT b)))) v):=by
  let t:=PR.comp (binaryCtorPR mul) (args2 a b)
  let u:=canonT a
  let w:=canonT b
  let out:=arithmeticOutput mul u w
  let p:=graphValueCode (binaryCtorPR mul) o (args2 a b)
  let q:=termGraph o a e u
  let r:=termGraph o b e w
  let s:=arithmeticGraphTemplate mul o u w
  let z:=termGraph o t e out
  let xs:=args7 (numeralAt a) (numeralAt b) e u w (numeralAt t) out
  let law:=directLawInstance (binaryTermDirectBody mul) cert o xs
  have hp:VForm (eval p v):=graphNumeralValid _ _ _ _ _
  have hq:=termGraphValid o a e u v he.1 hu.1
  have hr:=termGraphValid o b e w v he.1 hw.1
  have hout:LowTerm o out v:=by cases mul <;> first | exact lowAdd o u w v hu hw | exact lowMul o u w v hu hw
  have hz:=termGraphValid o t e out v he.1 hout.1
  have hs:VForm (eval s v):=by
    unfold s arithmeticGraphTemplate
    apply graphTemplateValid
    · intro i;refine Fin.cases hu.1 (fun j=>Fin.cases hw.1 (fun z=>z.elim0) j) i
    · exact hout.1
  have hx:∀ j,LowTerm o (xs j) v:=by
    intro j
    refine Fin.cases (lowNumeral _ _ _) (fun j=>Fin.cases (lowNumeral _ _ _) (fun j=>Fin.cases he
      (fun j=>Fin.cases hu (fun j=>Fin.cases hw (fun j=>Fin.cases (lowNumeral _ _ _) (fun _=>hout) j) j) j) j) j) j
  have hl:=directLawInstanceValid (binaryTermDirectBody mul) cert o xs v hc hbound hx
  unfold xs at hl
  rw [binaryLawParity] at hl
  have hP:=weakenValid _ _ _ v hg hp (d.compileValid hd k o (args2 a b) v hb)
  have hS:=weakenValid _ _ _ v hg hs (arithmeticTermProofValid mul arithCert o u w v ha hab hu hw)
  have hRS:=ctxAndValid g r s childb _ v hg hr hs hcb hS
  have hrs:=andCodeValid r s v hr hs
  have hQRS:=ctxAndValid g q (mkAnd r s) childa _ v hg hq hrs hca hRS
  exact ctxLaw2Valid g p _ z _ _ law v hg hp (andCodeValid q _ v hq hrs) hz hP hQRS hl
def succSourceProof (d:GraphProofData succCtorPR)(cert:Nat)(o e n a child:PR k):PR k:=
  succContextProof d cert o e (agreementContext o e n) a child

theorem succSourceProofValid (d:GraphProofData succCtorPR)(cert:Nat)(o e n a child:PR k)(v:Fin k→M)
    (hd:d.Valid)(hb:d.Bounded (eval o v))
    (hc:test checkedPR cert (encodeFormula (positionalLaw succDirectBody))=1)
    (hbound:lit (formCode (positionalLaw succDirectBody))<ₚeval o v)
    (he:LowTerm o e v)(hu:LowTerm o (canonT a) v)
    (hchild:VProof (eval child v) (eval (termSourceGoal o a e (agreementContext o e n)) v)):
    VProof (eval (succSourceProof d cert o e n a child) v)
      (eval (mkImp (agreementContext o e n) (termGraph o (PR.comp succCtorPR (fun _=>a)) e (mkSucc (canonT a)))) v):=by
  exact succContextProofValid d cert o e _ a child v hd hb hc hbound he hu (agreementContextValid o e n v he.1) hchild

def binarySourceProof (mul:Bool)(d:GraphProofData (binaryCtorPR mul))(cert arithCert:Nat)
    (o e n a b childa childb:PR k):PR k:=
  binaryContextProof mul d cert arithCert o e (agreementContext o e n) a b childa childb

theorem binarySourceProofValid (mul:Bool)(d:GraphProofData (binaryCtorPR mul))(cert arithCert:Nat)
    (o e n a b childa childb:PR k)(v:Fin k→M)
    (hd:d.Valid)(hb:d.Bounded (eval o v))
    (hc:test checkedPR cert (encodeFormula (positionalLaw (binaryTermDirectBody mul)))=1)
    (hbound:lit (formCode (positionalLaw (binaryTermDirectBody mul)))<ₚeval o v)
    (ha:test checkedPR arithCert (encodeFormula (arithmeticGraphLaw mul))=1)
    (hab:lit (formCode (arithmeticGraphLaw mul))<ₚeval o v)
    (he:LowTerm o e v)(hu:LowTerm o (canonT a) v)(hw:LowTerm o (canonT b) v)
    (hca:VProof (eval childa v) (eval (termSourceGoal o a e (agreementContext o e n)) v))
    (hcb:VProof (eval childb v) (eval (termSourceGoal o b e (agreementContext o e n)) v)):
    VProof (eval (binarySourceProof mul d cert arithCert o e n a b childa childb) v)
      (eval (mkImp (agreementContext o e n) (termGraph o (PR.comp (binaryCtorPR mul) (args2 a b)) e
        (arithmeticOutput mul (canonT a) (canonT b)))) v):=by
  exact binaryContextProofValid mul d cert arithCert o e _ a b childa childb v hd hb hc hbound ha hab he hu hw
    (agreementContextValid o e n v he.1) hca hcb
#print axioms binarySourceProofValid
end PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
