import OrdinalAnalysisAdaptersPAClockReflection436.ExLawParity
import OrdinalAnalysisAdaptersPAClockReflection436.UpdatedContextRoster
import OrdinalAnalysisAdaptersPAClockReflection436.FormulaEnvironmentSubstitution
import OrdinalAnalysisAdaptersPAClockReflection436.QuantifiedReceiptAssembly
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 22000000
set_option maxRecDepth 12000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.Bridge Aperture.Code
open PALogic.Schematic.Numeric
open PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.NumericSyntax (freePR formHeightPR varPR)
open PALogic.Spec.PA.Certificate.NumericalCheck.Model PALogic.Spec.PA.Certificate.NumericalCheck
open L2Logic.DirectGraph
open Aperture.Graded.ArrowFloor.Candidate (args3)
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Aperture.PRA.Model M] {k:Nat}
attribute [local irreducible] graphTemplate mkImp directLawInstance maskedContext updatedContextProof

structure ExistsSourceData where
  update:UpdateSourceData
  ctor:GraphProofData exCtorPR
  total:Nat
  law:Nat

def ExistsSourceData.Valid (d:ExistsSourceData):Prop:=
  d.update.Valid ∧ d.ctor.Valid ∧ test checkedPR d.total (encodeFormula (positionalLaw updateTotalBody))=1 ∧
    test checkedPR d.law (encodeFormula (positionalLaw exDirectBody))=1

def ExistsSourceData.Bounded (d:ExistsSourceData)(o:M):Prop:=
  d.update.Bounded o ∧ d.ctor.Bounded o ∧ lit (formCode (positionalLaw updateTotalBody))<ₚo ∧ lit (formCode (positionalLaw exDirectBody))<ₚo

theorem varDifferentAbsent (x y:PR k)(v:Fin k→M)(h:eval y v≠eval x v):
    at2 varPR (Aperture.PRA.Packed.G (eval (mkVar x) v)) (eval y v)=Z:=by
  rw [rawVar,varN]
  change at2 varPR (pairN Z (eval x v)) (eval y v)=Z
  rw [varVar,ite_eq_right h]

theorem numeralAbsent (x z:PR k)(v:Fin k→M):
    at2 varPR (Aperture.PRA.Packed.G (eval (numeralAt x) v)) (eval z v)=Z:=by
  rw [numeralAtRaw,numeralNoVar]

def totalUpdateProof (cert:Nat)(o x a y:PR k):PR k:=
  let xs:=args3 (numeralAt x) (mkVar x) (mkVar a)
  let U:=updateGraph o x (mkVar x) (mkVar a) (mkVar y)
  mpProof (template o updateTotalBody xs) (mkEx y U)
    (directExToLow updateTotalInner o y xs) (directLawInstance updateTotalBody cert o xs)

theorem totalUpdateProofValid (cert:Nat)(o x a y:PR k)(v:Fin k→M)
    (hc:test checkedPR cert (encodeFormula (positionalLaw updateTotalBody))=1)
    (hb:lit (formCode (positionalLaw updateTotalBody))<ₚeval o v)
    (hx:eval x v≤ₚeval o v)(ha:eval a v≤ₚeval o v)(hy:eval y v≤ₚeval o v)
    (hxy:eval y v≠eval x v)(hay:eval y v≠eval a v):
    VProof (eval (totalUpdateProof cert o x a y) v)
      (eval (mkEx y (updateGraph o x (mkVar x) (mkVar a) (mkVar y))) v):=by
  let xs:=args3 (numeralAt x) (mkVar x) (mkVar a)
  have hxs:∀i,LowTerm o (xs i) v:=by
    intro i;refine Fin.cases (lowNumeral _ _ _) (fun j=>Fin.cases (lowVar _ _ _ hx) (fun z=>Fin.cases (lowVar _ _ _ ha) (fun w=>w.elim0) z) j) i
  have hfree:∀i,at2 varPR (Aperture.PRA.Packed.G (eval (xs i) v)) (eval y v)=Z:=by
    intro j;exact Fin.cases (numeralAbsent x y v) (fun q=>Fin.cases (varDifferentAbsent x y v hxy) (fun z=>Fin.cases (varDifferentAbsent a y v hay) (fun w=>w.elim0) z) q) j
  have ht:=directLawInstanceValid updateTotalBody cert o xs v hc hb hxs
  have hl:=directExToLowValid updateTotalInner o y xs v hxs hy hfree
  unfold xs at hl
  rw [updateTotalInnerParity] at hl
  exact mpProofValid _ _ _ _ v hl ht
    (validEx _ _ _ (updateGraphValid _ _ _ _ _ _ (validVar _ _) (validVar _ _) (validVar _ _)))

def maskedExistsProof (d:ExistsSourceData)(o n x q a y c:PR k):PR k:=
  let f:=PR.comp exCtorPR (args2 x q)
  let e:=mkVar a
  let e':=mkVar y
  let g:=maskedContext sourceFreeMask o e n f
  let p:=canonF q
  let U:=updateGraph o x (mkVar x) e e'
  let B:=rawWitnessCode true o q e'
  let W:=template o exReceiptOuter (exOuterArgs x q e f)
  let E:=template o exReceiptMiddle (exMiddleArgs x q e f)
  let R:=rawWitnessCode true o f e
  let gc:=maskedContext sourceFreeMask o e' n q
  let h:=mkAnd g U
  let updated:=updatedContextProof d.update sourceFreeMask sourceFreeMask o n f q x e e'
  let renamed:=renameEnvironmentProof o q n a y c
  let child:=impChainProof h gc (mkImp p B) updated renamed
  let i:=directExIntro exReceiptInner o e' (exMiddleArgs x q e f)
  let total:=totalUpdateProof d.total o x a y
  let first:=existentialUpdateProof y g p U B E child i total
  let outerIntro:=directExIntro exReceiptMiddle o (mkVar x) (exOuterArgs x q e f)
  let cW:=existentialSourceProof x g p E W first outerIntro
  let A:=graphNumeral exCtorPR o (args2 x q) f
  let ca:=d.ctor.compile k o (args2 x q)
  let law:=directLawInstance exDirectBody d.law o (exOuterArgs x q e f)
  quantifiedReceiptAssembly g (mkEx x p) A W R ca cW law

theorem maskedExistsProofValid (d:ExistsSourceData)(o n x q a y c:PR k)(v:Fin k→M)
    (hd:d.Valid)(hb:d.Bounded (eval o v))
    (hn:eval n v≤ₚeval o v)(ha:eval a v≤ₚeval o v)(hy:eval y v≤ₚeval o v)
    (hna:eval n v≤ₚeval a v)(hny:eval n v≤ₚeval y v)(hay:eval y v≠eval a v)
    (hx:eval x v<ₚeval n v)
    (hq:at1 formHeightPR (eval q v)≠Z)(hqn:eval q v<ₚeval n v)
    (hfn:eval (PR.comp exCtorPR (args2 x q)) v<ₚeval n v)
    (hc:VProof (eval c v) (eval (maskedFormulaGoal o q (mkVar a) n) v)):
    VProof (eval (maskedExistsProof d o n x q a y c) v)
      (eval (maskedFormulaGoal o (PR.comp exCtorPR (args2 x q)) (mkVar a) n) v):=by
  let f:=PR.comp exCtorPR (args2 x q)
  let e:=mkVar a
  let e':=mkVar y
  let g:=maskedContext sourceFreeMask o e n f
  let p:=canonF q
  let U:=updateGraph o x (mkVar x) e e'
  let B:=rawWitnessCode true o q e'
  let W:=template o exReceiptOuter (exOuterArgs x q e f)
  let E:=template o exReceiptMiddle (exMiddleArgs x q e f)
  let R:=rawWitnessCode true o f e
  let gc:=maskedContext sourceFreeMask o e' n q
  let h:=mkAnd g U
  let updated:=updatedContextProof d.update sourceFreeMask sourceFreeMask o n f q x e e'
  let renamed:=renameEnvironmentProof o q n a y c
  let child:=impChainProof h gc (mkImp p B) updated renamed
  let i:=directExIntro exReceiptInner o e' (exMiddleArgs x q e f)
  let total:=totalUpdateProof d.total o x a y
  let first:=existentialUpdateProof y g p U B E child i total
  let outerIntro:=directExIntro exReceiptMiddle o (mkVar x) (exOuterArgs x q e f)
  let cW:=existentialSourceProof x g p E W first outerIntro
  let A:=graphNumeral exCtorPR o (args2 x q) f
  let ca:=d.ctor.compile k o (args2 x q)
  let law:=directLawInstance exDirectBody d.law o (exOuterArgs x q e f)
  have hxo:eval x v≤ₚeval o v:=leTrans (leTrans (leStep _) hx) hn
  have hxa:eval x v<ₚeval a v:=leTrans hx hna
  have hxy:eval x v<ₚeval y v:=leTrans hx hny
  have hqa:eval q v<ₚeval a v:=leTrans hqn hna
  have hqy:eval q v<ₚeval y v:=leTrans hqn hny
  have hfy:eval f v<ₚeval y v:=leTrans hfn hny
  have he:=lowVar o a v ha
  have he':=lowVar o y v hy
  have houter:∀j,LowTerm o (exOuterArgs x q e f j) v:=by
    intro j;refine Fin.cases (lowNumeral _ _ _) (fun k=>Fin.cases (lowNumeral _ _ _) (fun z=>Fin.cases he (fun _=>lowNumeral _ _ _) z) k) j
  have hmiddle:∀j,LowTerm o (exMiddleArgs x q e f j) v:=fun j=>Fin.cases (lowVar _ _ _ hxo) houter j
  have hg:=maskedContextValid sourceFreeMask o e n f v he.1
  have hp:VForm (eval p v):=by unfold p;rw [canonFE];exact (canonFValid _).mpr hq
  have hU:=updateGraphValid o x (mkVar x) e e' v (validVar _ _) he.1 he'.1
  have hB:=rawWitnessCodeValid true o q e' v he'.1
  have hW:=templateValid exReceiptOuter o _ v (fun j=>(houter j).1)
  have hE:=templateValid exReceiptMiddle o _ v (fun j=>(hmiddle j).1)
  have hR:=rawWitnessCodeValid true o f e v he.1
  have hf:at1 formHeightPR (eval f v)≠Z:=by
    unfold f;rw [exCtorRead,exRawM,formNeg,formAll,formNeg,uPos,uPos,uPos]
    exact hq
  have hcUpdate:=updatedContextProofValid d.update sourceFreeMask sourceFreeMask o n f q x e e' v hd.1 hb.1 he he' hn hxo
    (fun i _ hne hm=>by unfold f;rw [exCtorRead];exact exMaskChild _ _ _ hne hm)
  have hcRename:=renameEnvironmentProofValid o q n a y c v hq ha hy hna hqa hqy hc
  have hh:=andCodeValid g U v hg hU
  have hgc:=maskedContextValid sourceFreeMask o e' n q v he'.1
  have hchild:VProof (eval child v) (eval (mkImp h (mkImp p B)) v):=
    impChainValid h gc (mkImp p B) updated renamed v hh hgc (validImp _ _ _ hp hB) hcUpdate hcRename
  have hi:=directExIntroValid exReceiptInner o e' _ v he' hmiddle
  rw [exReceiptInnerParity] at hi
  have htotal:=totalUpdateProofValid d.total o x a y v hd.2.2.1 hb.2.2.1 hxo ha hy (ltNe hxy).symm hay
  have hgy:at2 freePR (Aperture.PRA.Packed.G (eval g v)) (eval y v)=Z:=
    maskedSourceCtxAbsent o f e n v _ (varDifferentAbsent a y v hay) (formFreeAbove _ _ hfy hf)
  have hpy:at2 freePR (Aperture.PRA.Packed.G (eval p v)) (eval y v)=Z:=by unfold p;rw [canonFE,sndPair];exact formFreeAbove _ _ hqy hq
  have houterY:∀j,at2 varPR (Aperture.PRA.Packed.G (eval (exOuterArgs x q e f j) v)) (eval y v)=Z:=by
    intro j;exact Fin.cases (numeralAbsent x y v) (fun k=>Fin.cases (numeralAbsent q y v)
      (fun w=>Fin.cases (varDifferentAbsent a y v hay) (fun _=>numeralAbsent f y v) w) k) j

  have hmiddleY:∀j,at2 varPR (Aperture.PRA.Packed.G (eval (exMiddleArgs x q e f j) v)) (eval y v)=Z:=
    fun j=>Fin.cases (varDifferentAbsent x y v (ltNe hxy).symm) houterY j
  have hEy:=directTemplateAbsent exReceiptMiddle o _ v _ (fun j=>(hmiddle j).1) hmiddleY
  have hfirst:=existentialUpdateProofValid y g p U B E child i total v hg hp hU hB hE hgy hpy hEy hchild hi htotal
  have houterI:=directExIntroValid exReceiptMiddle o (mkVar x) _ v (lowVar _ _ _ hxo) houter
  have hgx:at2 freePR (Aperture.PRA.Packed.G (eval g v)) (eval x v)=Z:=by
    apply maskedSourceCtxAbsent
    · exact varDifferentAbsent a x v (ltNe hxa)
    · unfold f;rw [exCtorRead];have h:=exBinderAbsent (eval x v) (eval q v);rw [sourceFreeMaskRead] at h;exact h
  have houterX:∀j,at2 varPR (Aperture.PRA.Packed.G (eval (exOuterArgs x q e f j) v)) (eval x v)=Z:=by
    intro j;exact Fin.cases (numeralAbsent x x v) (fun k=>Fin.cases (numeralAbsent q x v)
      (fun w=>Fin.cases (varDifferentAbsent a x v (ltNe hxa)) (fun _=>numeralAbsent f x v) w) k) j

  have hWx:=directTemplateAbsent exReceiptOuter o _ v _ (fun j=>(houter j).1) houterX
  have hcW:=existentialSourceProofValid x g p E W first outerIntro v hg hp hE hW hgx hWx hfirst houterI
  have hA:=graphNumeralValid exCtorPR o (args2 x q) f v
  have hca:VProof (eval ca v) (eval A v):=d.ctor.compileValid hd.2.1 k o (args2 x q) v hb.2.1
  have hl:=directLawInstanceValid exDirectBody d.law o _ v hd.2.2.2 hb.2.2.2 houter
  rw [exReceiptLawParity] at hl
  have res:=quantifiedReceiptAssemblyValid g (mkEx x p) A W R ca cW law v hg (validEx _ _ _ hp) hA hW hR hca hcW hl
  have eq:=nativeExExact x q v hq
  have target:eval (mkImp g (mkImp (mkEx x p) R)) v=eval (maskedFormulaGoal o f e n) v:=by
    unfold maskedFormulaGoal
    exact impCodeCongr v rfl (impCodeCongr v eq rfl)
  rw [target] at res
  exact res
#print axioms maskedExistsProofValid
end PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
