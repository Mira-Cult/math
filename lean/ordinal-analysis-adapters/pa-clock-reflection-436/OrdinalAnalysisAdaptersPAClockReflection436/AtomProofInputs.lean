import OrdinalAnalysisAdaptersPAClockReflection436.FormulaSourceSyntax
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.Bridge Aperture.Code
open PALogic.Schematic.Numeric PALogic.PRRepresentation
open PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.Certificate.NumericalCheck.Model PALogic.Spec.PA.Certificate.NumericalCheck
open L2Logic.DirectGraph
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Aperture.PRA.Model M] {k:Nat}
attribute [local irreducible] graphTemplate positionalTermProof

def termCourseProof (d:TermSourceData)(o e n t:PR k):PR k:=
  two d.course t (sourceParameter o e n)

theorem termCourseProofValid (d:TermSourceData)(o e n t:PR k)(v:Fin k→M)
    (hd:d.Valid)(hb:d.Bounded (eval o v))(he:LowTerm o e v)
    (hn:eval n v≤ₚeval o v)(ht:at1 termHeightPR (eval t v)≠Z)(hlt:eval t v<ₚeval n v):
    VProof (eval (termCourseProof d o e n t) v)
      (eval (termSourceGoal o t e (agreementContext o e n)) v) := by
  have henv:LowTerm (.proj 0:PR 2) (.proj 1) (push (eval o v) (push (eval e v) Fin.elim0)):=by
    refine ⟨?_,fun y hy=>?_⟩
    · rw [Equations.proj];exact he.1
    · simp only [Equations.proj] at hy ⊢
      exact he.2 _ hy
  have h:=termCourseValid d hd (eval o v) (eval e v) (eval n v) (eval t v) hb henv hn ht hlt
  rw [termTargetRead o t e n v he.1 ht] at h
  rw [termCourseProof,twoE,sourceParameter,pairE,pairE]
  exact h

def atomBridgeProof (l neg:Bool)(cert:Nat)(o u w:PR k):PR k:=
  positionalTermProof (atomGraphBridgeBody l neg) cert o (args2 u w)

theorem atomBridgeProofValid (l neg:Bool)(cert:Nat)(o u w:PR k)(v:Fin k→M)
    (hc:test checkedPR cert (encodeFormula (atomGraphBridgeLaw l neg))=1)
    (hb:lit (formCode (atomGraphBridgeLaw l neg))<ₚeval o v)
    (hu:LowTerm o u v)(hw:LowTerm o w v):
    VProof (eval (atomBridgeProof l neg cert o u w) v)
      (eval (mkImp (atomNativeTemplate l neg u w) (atomTruthCode l neg o u w)) v) := by
  let xs:=args2 u w
  have hx:∀i,LowTerm o (xs i) v:=by intro i;exact Fin.cases hu (fun _=>hw) i
  have h:=positionalTermProofValid (atomGraphBridgeBody l neg) cert o xs v hc (atomBridgeClosed l neg) hb hx
  rw [atomGraphTemplateEq _ _ _ _ _ (termPosEnvValid xs v (fun i=>(hx i).1))] at h
  have eq0:termPosEnv xs 0=u:=rfl
  have eq1:termPosEnv xs 1=w:=rfl
  rw [eq0,eq1] at h
  have eq:(fun i:Fin 2=>termPosEnv xs i.val)=args2 u w:=by funext i;refine Fin.cases rfl (fun j=>Fin.cases rfl (fun z=>z.elim0) j) i
  rw [eq] at h
  exact h

theorem heightFlagValue (t:M)(ht:at1 termHeightPR t≠Z):
    at1 heightFlagPR t=S Z := by
  have hn:Z<ₚ at1 termHeightPR t:=by
    obtain ⟨a,e⟩:=casesZS (at1 termHeightPR t) |>.resolve_left ht
    rw [e];exact leSucc (leZ _)
  have h:holds (positiveHeightG (L2Logic.PredicateMacro.Arg.var (0:Fin 1))) (push t Fin.elim0) :=
    (heightGExact _ _).mpr hn
  rw [positiveHeightG,holdsOne] at h
  exact h

def heightProof (d:GraphProofData heightFlagPR)(o t:PR k):PR k:=d.compile k o (fun _=>t)

theorem heightProofValid (d:GraphProofData heightFlagPR)(o t:PR k)(v:Fin k→M)
    (hd:d.Valid)(hb:d.Bounded (eval o v))(ht:at1 termHeightPR (eval t v)≠Z):
    VProof (eval (heightProof d o t) v) (eval (heightFormula o t) v) := by
  have h:=d.compileValid hd k o (fun _=>t) v hb
  have eq:eval (graphValueCode heightFlagPR o (fun _=>t)) v=eval (heightFormula o t) v:=by
    unfold heightFormula graphValueCode graphNumeral
    apply graphTemplateCongr _ _ _ _ _ _ _ _ (fun _=>numeralAtValid _ _) (fun _=>numeralAtValid _ _) (numeralAtValid _ _) (validSucc _ _ (validZero _))
    · intro i;rfl
    · apply canonicalTermEq (numeralAtValid _ _) (validSucc _ _ (validZero _))
      rw [numeralAtRaw,Equations.comp,rawSucc,rawZero]
      have e:eval heightFlagPR (fun _=>eval t v)=S Z:=by
        have eq:(fun _:Fin 1=>eval t v)=push (eval t v) Fin.elim0:=by funext i;exact Fin.cases rfl (fun j=>j.elim0) i
        rw [eq];exact heightFlagValue _ ht
      rw [e,numeralRawSucc,numeralRawZero]
    · rfl
  rw [eq] at h
  exact h
#print axioms termCourseProofValid
#print axioms atomBridgeProofValid
#print axioms heightProofValid
end PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
