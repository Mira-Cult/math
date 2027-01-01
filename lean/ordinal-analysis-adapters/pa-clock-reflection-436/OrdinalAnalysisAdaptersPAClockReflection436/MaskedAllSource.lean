import OrdinalAnalysisAdaptersPAClockReflection436.AllLawParity
import OrdinalAnalysisAdaptersPAClockReflection436.SourceAllLogic
import OrdinalAnalysisAdaptersPAClockReflection436.ProfileTermProof
import OrdinalAnalysisAdaptersPAClockReflection436.SyntaxReceiptSource
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 25000000
set_option maxRecDepth 12000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.Bridge Aperture.Code
open PALogic.Schematic.Numeric
open PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.NumericSyntax (freePR formHeightPR varPR termHeightPR)
open PALogic.Spec.PA.Certificate.NumericalCheck.Model PALogic.Spec.PA.Certificate.NumericalCheck
open L2Logic.DirectGraph
open Aperture.Graded.ArrowFloor.Candidate Aperture.Graded.ArrowFloor.Model
open scoped Aperture.PRA.Packed
variable {M:Type} [Aperture.PRA.Ops M] [Aperture.PRA.Model M] {k:Nat}
attribute [local irreducible] graphTemplate mkImp directLawInstance maskedContext updatedContextProof

structure AllSourceData where
  update:UpdateSourceData
  ctor:GraphProofData allCtorPR
  height:GraphProofData heightFlagPR
  fresh:GraphProofData varPR
  syntaxData:GraphProofData syntaxReceiptFlag
  terms:TermSourceData
  total:Nat
  back:Nat
  syntaxCert:Nat
  law:Nat

def AllSourceData.Valid (d:AllSourceData):Prop:=
  d.update.Valid ∧ d.ctor.Valid ∧ d.height.Valid ∧ d.fresh.Valid ∧ d.syntaxData.Valid ∧ d.terms.Valid ∧
  test checkedPR d.total (encodeFormula (positionalLaw updateTotalBody))=1 ∧
  test checkedPR d.back (encodeFormula ltGraphBackLaw)=1 ∧
  test checkedPR d.syntaxCert (encodeFormula (positionalLaw syntaxFromReceiptBody))=1 ∧
  test checkedPR d.law (encodeFormula (positionalLaw allDirectBody))=1

def AllSourceData.Bounded (d:AllSourceData)(o:M):Prop:=
  d.update.Bounded o ∧ d.ctor.Bounded o ∧ d.height.Bounded o ∧ d.fresh.Bounded o ∧ d.syntaxData.Bounded o ∧ d.terms.Bounded o ∧
  lit (formCode (positionalLaw updateTotalBody))<ₚo ∧ lit (formCode ltGraphBackLaw)<ₚo ∧
  lit (formCode (positionalLaw syntaxFromReceiptBody))<ₚo ∧ lit (formCode (positionalLaw allDirectBody))<ₚo

theorem boundFreshFormulaValid (o b x:PR k)(v:Fin k→M):
    VForm (eval (boundFreshFormula o b x) v):=
  graphTemplateValid _ _ _ _ _ (fun i=>Fin.cases (numeralAtValid _ _) (fun _=>numeralAtValid _ _) i) (validZero _)

theorem boundFreshProofValid (d:GraphProofData varPR)(o b x:PR k)(v:Fin k→M)
    (hd:d.Valid)(hb:d.Bounded (eval o v))(hf:at2 varPR (eval b v) (eval x v)=Z):
    VProof (eval (d.compile k o (args2 b x)) v) (eval (boundFreshFormula o b x) v):=by
  have h:=d.compileValid hd k o (args2 b x) v hb
  have eq:eval (graphValueCode varPR o (args2 b x)) v=eval (boundFreshFormula o b x) v:=by
    unfold graphValueCode graphNumeral boundFreshFormula
    apply graphTemplateCongr _ _ _ _ _ _ _ _ (fun _=>numeralAtValid _ _) (fun i=>Fin.cases (numeralAtValid _ _) (fun _=>numeralAtValid _ _) i)
      (numeralAtValid _ _) (validZero _)
    · intro i;exact Fin.cases rfl (fun _=>rfl) i
    · apply canonicalTermEq (numeralAtValid _ _) (validZero _)
      rw [numeralAtRaw,Equations.comp,rawZero]
      have e:(fun i=>eval (args2 b x i) v)=push (eval b v) (push (eval x v) Fin.elim0):=by funext i;refine Fin.cases rfl (fun j=>Fin.cases rfl (fun z=>z.elim0) j) i
      rw [e]
      change at1 numeralRaw (at2 varPR (eval b v) (eval x v))=_
      rw [hf,numeralRawZero]
    · rfl
  rw [eq] at h;exact h

def maskedAllRows (d:AllSourceData)(o n x b q a y rq c:PR k):List (PR k×PR k):=
  let f:=PR.comp allCtorPR (args3 x b q)
  let e:=mkVar a
  let e':=mkVar y
  let g:=maskedContext sourceFreeMask o e n f
  let p:=canonF q
  let P:=nativeBounded x b q
  let U:=updateGraph o x (mkVar x) e e'
  let B:=rawWitnessCode true o q e'
  let W:=template o allReceiptUniversal (allOuterArgs x b q e f)
  let E:=template o allReceiptEx (allMiddleArgs x b q e f)
  let gc:=maskedContext sourceFreeMask o e' n q
  let h:=mkAnd g P
  let updated:=updatedContextProof d.update sourceFreeMask sourceFreeMask o n f q x e e'
  let renamed:=renameEnvironmentProof o q n a y c
  let child:=impChainProof (mkAnd g U) gc (mkImp p B) updated renamed
  let i:=directExIntro allReceiptInner o e' (allMiddleArgs x b q e f)
  let total:=totalUpdateProof d.total o x a y
  let cE:=existentialUpdateProof y g p U B E child i total
  let L:=atomTruthCode true false o (mkVar x) (canonT b)
  let N:=mkLt (mkVar x) (canonT b)
  let inst:=allElimProof x (mkVar x) (mkImp N p)
  let back:=ltGraphBackProof d.back o (mkVar x) (canonT b)
  let ren:=directBinderRename allReceiptBody o (childBinder o allReceiptBody) x (allOuterArgs x b q e f)
  let cW:=boundedWitnessProof x g P L N p E W cE inst back ren
  let A:=graphNumeral allCtorPR o (args3 x b q) f
  [(A,weakenCode h A (d.ctor.compile k o (args3 x b q))),
   (heightFormula o b,weakenCode h (heightFormula o b) (heightProof d.height o b)),
   (boundFreshFormula o b x,weakenCode h (boundFreshFormula o b x) (d.fresh.compile k o (args2 b x))),
   (termGraph o b e (canonT b),impChainProof h g (termGraph o b e (canonT b)) (andLeftProof g P)
      (profileTermProof d.terms sourceProfile o e n f b)),
   (rawWitnessCode false o q mkZero,weakenCode h (rawWitnessCode false o q mkZero)
     (syntaxReceiptProof d.syntaxData d.syntaxCert o rq q)),(W,cW)]

def maskedAllProof (d:AllSourceData)(o n x b q a y rq c:PR k):PR k:=
  let f:=PR.comp allCtorPR (args3 x b q)
  let e:=mkVar a
  let g:=maskedContext sourceFreeMask o e n f
  let P:=nativeBounded x b q
  let h:=mkAnd g P
  let R:=rawWitnessCode true o f e
  let rows:=maskedAllRows d o n x b q a y rq c
  let law:=directLawInstance allDirectBody d.law o (allOuterArgs x b q e f)
  curryProof g P R (ctxLaw1 h (graphConjCode (rows.map Prod.fst)) R (ctxConjProof h rows) law)

theorem maskedAllProofValid (d:AllSourceData)(o n x b q a y rq c:PR k)(v:Fin k→M)
    (hd:d.Valid)(hb:d.Bounded (eval o v))
    (hn:eval n v≤ₚeval o v)(ha:eval a v≤ₚeval o v)(hy:eval y v≤ₚeval o v)
    (hna:eval n v≤ₚeval a v)(hny:eval n v≤ₚeval y v)(hay:eval y v≠eval a v)
    (hx:eval x v<ₚeval n v)
    (ht:at1 termHeightPR (eval b v)≠Z)(hbn:eval b v<ₚeval n v)
    (hfresh:at2 varPR (eval b v) (eval x v)=Z)
    (hq:at1 formHeightPR (eval q v)≠Z)(hqn:eval q v<ₚeval n v)
    (hfn:eval (PR.comp allCtorPR (args3 x b q)) v<ₚeval n v)
    (hrq:acceptedM (eval rq v))(hrqm:at1 (mode I) (eval rq v)=Z)(hrqf:at1 (form I) (eval rq v)=eval q v)
    (hc:VProof (eval c v) (eval (maskedFormulaGoal o q (mkVar a) n) v)):
    VProof (eval (maskedAllProof d o n x b q a y rq c) v)
      (eval (maskedFormulaGoal o (PR.comp allCtorPR (args3 x b q)) (mkVar a) n) v):=by
  rcases hd with ⟨hupd,hctor,hheight,hfreshData,hsyntax,hterms,htotal,hback,hsyntaxCert,hlaw⟩
  rcases hb with ⟨bupd,bctor,bheight,bfresh,bsyntax,bterms,btotal,bback,bsyntaxCert,blaw⟩
  let f:=PR.comp allCtorPR (args3 x b q)
  let e:=mkVar a
  let e':=mkVar y
  let g:=maskedContext sourceFreeMask o e n f
  let p:=canonF q
  let P:=nativeBounded x b q
  let U:=updateGraph o x (mkVar x) e e'
  let B:=rawWitnessCode true o q e'
  let W:=template o allReceiptUniversal (allOuterArgs x b q e f)
  let E:=template o allReceiptEx (allMiddleArgs x b q e f)
  let gc:=maskedContext sourceFreeMask o e' n q
  let h:=mkAnd g P
  let updated:=updatedContextProof d.update sourceFreeMask sourceFreeMask o n f q x e e'
  let renamed:=renameEnvironmentProof o q n a y c
  let child:=impChainProof (mkAnd g U) gc (mkImp p B) updated renamed
  let i:=directExIntro allReceiptInner o e' (allMiddleArgs x b q e f)
  let total:=totalUpdateProof d.total o x a y
  let cE:=existentialUpdateProof y g p U B E child i total
  let L:=atomTruthCode true false o (mkVar x) (canonT b)
  let N:=mkLt (mkVar x) (canonT b)
  let inst:=allElimProof x (mkVar x) (mkImp N p)
  let back:=ltGraphBackProof d.back o (mkVar x) (canonT b)
  let ren:=directBinderRename allReceiptBody o (childBinder o allReceiptBody) x (allOuterArgs x b q e f)
  let cW:=boundedWitnessProof x g P L N p E W cE inst back ren
  let A:=graphNumeral allCtorPR o (args3 x b q) f
  let R:=rawWitnessCode true o f e
  have hxo:eval x v≤ₚeval o v:=leTrans (leTrans (leStep _) hx) hn
  have hbo:eval b v≤ₚeval o v:=leTrans (leTrans (leStep _) hbn) hn
  have hxa:eval x v<ₚeval a v:=leTrans hx hna
  have hxy:eval x v<ₚeval y v:=leTrans hx hny
  have hqa:eval q v<ₚeval a v:=leTrans hqn hna
  have hqy:eval q v<ₚeval y v:=leTrans hqn hny
  have hfy:eval f v<ₚeval y v:=leTrans hfn hny
  have hby:eval b v<ₚeval y v:=leTrans hbn hny
  have he:=lowVar o a v ha
  have he':=lowVar o y v hy
  have hbt:=lowCanonTerm o b v ht hbo
  have houter:∀j,LowTerm o (allOuterArgs x b q e f j) v:=by
    intro j;exact Fin.cases (lowNumeral _ _ _) (fun j1=>Fin.cases (lowNumeral _ _ _) (fun b=>Fin.cases (lowNumeral _ _ _)
      (fun c=>Fin.cases he (fun z=>Fin.cases hbt (fun _=>lowNumeral _ _ _) z) c) b) j1) j
  have hmiddle:∀j,LowTerm o (allMiddleArgs x b q e f j) v:=fun j=>Fin.cases (lowVar _ _ _ hxo) houter j
  have hg:=maskedContextValid sourceFreeMask o e n f v he.1
  have hp:VForm (eval p v):=by unfold p;rw [canonFE];exact (canonFValid _).mpr hq
  have hN:=validLt (mkVar x) (canonT b) v (validVar _ _) hbt.1
  have hP:=validAll x (mkImp N p) v (validImp _ _ _ hN hp)
  have hh:=andCodeValid g P v hg hP
  have hU:=updateGraphValid o x (mkVar x) e e' v (validVar _ _) he.1 he'.1
  have hB:=rawWitnessCodeValid true o q e' v he'.1
  have hW:=templateValid allReceiptUniversal o _ v (fun j=>(houter j).1)
  have hE:=templateValid allReceiptEx o _ v (fun j=>(hmiddle j).1)
  have hR:=rawWitnessCodeValid true o f e v he.1
  have hf:at1 formHeightPR (eval f v)≠Z:=by
    have eq:=nativeBoundedExact x b q v ht hq
    have hpv:VForm (eval (nativeBounded x b q) v):=hP
    rw [eq,canonFE,canonFValid] at hpv
    exact hpv
  have hcUpdate:=updatedContextProofValid d.update sourceFreeMask sourceFreeMask o n f q x e e' v hupd bupd he he' hn hxo
    (fun i _ hne hm=>by unfold f;rw [allCtorRead];exact allMaskChild _ _ _ _ hne hm)
  have hcRename:=renameEnvironmentProofValid o q n a y c v hq ha hy hna hqa hqy hc
  have hgc:=maskedContextValid sourceFreeMask o e' n q v he'.1
  have hchild:VProof (eval child v) (eval (mkImp (mkAnd g U) (mkImp p B)) v):=
    impChainValid _ gc (mkImp p B) updated renamed v (andCodeValid g U v hg hU) hgc (validImp _ _ _ hp hB) hcUpdate hcRename
  have hi:=directExIntroValid allReceiptInner o e' _ v he' hmiddle
  rw [allReceiptInnerParity] at hi
  have htotalPr:=totalUpdateProofValid d.total o x a y v htotal btotal hxo ha hy (ltNe hxy).symm hay
  have hgy:at2 freePR (Aperture.PRA.Packed.G (eval g v)) (eval y v)=Z:=
    maskedSourceCtxAbsent o f e n v _ (varDifferentAbsent a y v hay) (formFreeAbove _ _ hfy hf)
  have hpy:at2 freePR (Aperture.PRA.Packed.G (eval p v)) (eval y v)=Z:=by unfold p;rw [canonFE,sndPair];exact formFreeAbove _ _ hqy hq
  have hbY:at2 varPR (Aperture.PRA.Packed.G (eval (canonT b) v)) (eval y v)=Z:=by rw [canonTE,sndPair];exact rawTermNoHighVar _ _ ht hby
  have houterY:∀j,at2 varPR (Aperture.PRA.Packed.G (eval (allOuterArgs x b q e f j) v)) (eval y v)=Z:=by
    intro j;exact Fin.cases (numeralAbsent x y v) (fun j1=>Fin.cases (numeralAbsent b y v) (fun b=>Fin.cases (numeralAbsent q y v)
      (fun c=>Fin.cases (varDifferentAbsent a y v hay) (fun z=>Fin.cases hbY (fun _=>numeralAbsent f y v) z) c) b) j1) j
  have hmiddleY:∀j,at2 varPR (Aperture.PRA.Packed.G (eval (allMiddleArgs x b q e f j) v)) (eval y v)=Z:=
    fun j=>Fin.cases (varDifferentAbsent x y v (ltNe hxy).symm) houterY j
  have hEy:=directTemplateAbsent allReceiptEx o _ v _ (fun j=>(hmiddle j).1) hmiddleY
  have hcE:=existentialUpdateProofValid y g p U B E child i total v hg hp hU hB hE hgy hpy hEy hchild hi htotalPr
  have hgx:at2 freePR (Aperture.PRA.Packed.G (eval g v)) (eval x v)=Z:=by
    apply maskedSourceCtxAbsent
    · exact varDifferentAbsent a x v (ltNe hxa)
    · unfold f;rw [allCtorRead];have h:=allBinderAbsent (eval x v) (eval b v) (eval q v);rw [sourceFreeMaskRead] at h;exact h
  have hpx:at2 freePR (Aperture.PRA.Packed.G (eval P v)) (eval x v)=Z:=by unfold P nativeBounded;rw [rawAll,freeAll,ite_eq_left rfl]
  have hbX:at2 varPR (Aperture.PRA.Packed.G (eval (canonT b) v)) (eval x v)=Z:=by rw [canonTE,sndPair];exact hfresh
  have houterX:∀j,at2 varPR (Aperture.PRA.Packed.G (eval (allOuterArgs x b q e f j) v)) (eval x v)=Z:=by
    intro j;exact Fin.cases (numeralAbsent x x v) (fun j1=>Fin.cases (numeralAbsent b x v) (fun b=>Fin.cases (numeralAbsent q x v)
      (fun c=>Fin.cases (varDifferentAbsent a x v (ltNe hxa)) (fun z=>Fin.cases hbX (fun _=>numeralAbsent f x v) z) c) b) j1) j
  have hren:=directAllFromLowValid allReceiptBody o x (allOuterArgs x b q e f) v houter hxo houterX
  change VProof (eval ren v) (eval (mkImp (mkAll x (template o allReceiptBody (allMiddleArgs x b q e f))) W) v) at hren
  rw [allReceiptBodyParity] at hren
  have hinst:=nativeAllSelfValid x (mkImp N p) v (validImp _ _ _ hN hp)
  have hbackPr:=ltGraphBackProofValid d.back o (mkVar x) (canonT b) v hback bback (lowVar _ _ _ hxo) hbt
  have hL:VForm (eval L v):=templateValid _ _ _ _ (fun j=>Fin.cases (validVar _ _) (fun _=>hbt.1) j)
  have hcW:=boundedWitnessProofValid x g P L N p E W cE inst back ren v hg hP hL hN hp hE hW hgx hpx hcE hinst hbackPr hren
  have hA:=graphNumeralValid allCtorPR o (args3 x b q) f v
  have hca:VProof (eval (d.ctor.compile k o (args3 x b q)) v) (eval A v):=d.ctor.compileValid hctor k o (args3 x b q) v bctor
  have hHeight:=heightProofValid d.height o b v hheight bheight ht
  have hFresh:=boundFreshProofValid d.fresh o b x v hfreshData bfresh hfresh
  have hterm:=profileTermProofValid d.terms sourceProfile o e n f b v hterms bterms he hn ht hbn
    (by change SupportOk sourceFreeMask (eval n v) (eval b v) (eval f v);unfold f;rw [allCtorRead];exact allBoundSupport _ _ _ _ hfresh)
  have hsyntaxPr:=syntaxReceiptProofValid d.syntaxData d.syntaxCert o rq q v hsyntax bsyntax hsyntaxCert bsyntaxCert hrq hrqm hrqf
  have hHeightV:VForm (eval (heightFormula o b) v):=graphTemplateValid _ _ _ _ _ (fun _=>numeralAtValid _ _) (validSucc _ _ (validZero _))
  have hFreshV:=boundFreshFormulaValid o b x v
  have hTermV:=termGraphValid o b e (canonT b) v he.1 hbt.1
  have hSyntaxV:=rawWitnessCodeValid false o q mkZero v (validZero _)
  let rows:=maskedAllRows d o n x b q a y rq c
  have hrows:∀j∈rows,VForm (eval j.1 v) ∧ VProof (eval j.2 v) (eval (mkImp h j.1) v):=by
    intro j hj
    change j∈[(A,weakenCode h A (d.ctor.compile k o (args3 x b q))),
      (heightFormula o b,weakenCode h (heightFormula o b) (heightProof d.height o b)),
      (boundFreshFormula o b x,weakenCode h (boundFreshFormula o b x) (d.fresh.compile k o (args2 b x))),
      (termGraph o b e (canonT b),impChainProof h g (termGraph o b e (canonT b)) (andLeftProof g P) (profileTermProof d.terms sourceProfile o e n f b)),
      (rawWitnessCode false o q mkZero,weakenCode h (rawWitnessCode false o q mkZero) (syntaxReceiptProof d.syntaxData d.syntaxCert o rq q)),
      (W,cW)] at hj
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨hA,weakenValid _ _ _ v hh hA hca⟩
    · exact ⟨hHeightV,weakenValid _ _ _ v hh hHeightV hHeight⟩
    · exact ⟨hFreshV,weakenValid _ _ _ v hh hFreshV hFresh⟩
    · exact ⟨hTermV,impChainValid _ _ _ _ _ v hh hg hTermV (andLeftValid g P v hg hP) hterm⟩
    · exact ⟨hSyntaxV,weakenValid _ _ _ v hh hSyntaxV hsyntaxPr⟩
    · exact ⟨hW,hcW⟩
  have hC:=ctxConjValid h rows v hh hrows
  have hCV:=graphConjCodeValid (rows.map Prod.fst) v (by intro j hj;obtain ⟨a,ha,rfl⟩:=List.mem_map.mp hj;exact (hrows a ha).1)
  have hLaw:=directLawInstanceValid allDirectBody d.law o _ v hlaw blaw houter
  rw [allReceiptLawParity] at hLaw
  have hres:=curryValid g P R _ v hg hP hR (ctxLaw1Valid h (graphConjCode (rows.map Prod.fst)) R _ _ v hh hCV hR hC hLaw)
  have eq:=nativeBoundedExact x b q v ht hq
  have target:eval (mkImp g (mkImp P R)) v=eval (maskedFormulaGoal o f e n) v:=by
    unfold maskedFormulaGoal
    exact impCodeCongr v rfl (impCodeCongr v eq rfl)
  rw [target] at hres
  exact hres
#print axioms maskedAllProofValid
end PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
