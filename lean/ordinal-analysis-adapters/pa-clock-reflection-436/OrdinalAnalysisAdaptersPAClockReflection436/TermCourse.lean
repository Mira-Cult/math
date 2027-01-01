import OrdinalAnalysisAdaptersPAClockReflection436.TermSourceData
import OrdinalAnalysisAdaptersPAClockReflection436.TermProfileTarget
import PRALogic.ModelAutomation.ParametricRow
import OrdinalAnalysisAdaptersPAModel436.StrongQFModel
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 18000000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Course Aperture.PRA.Packed.Course.ParamRow Aperture.Bridge Aperture.Code
open PALogic.Schematic.Numeric
open PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.Certificate.NumericalCheck.Model PALogic.Spec.PA.Certificate.NumericalCheck
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Aperture.PRA.Model M]
attribute [local irreducible] graphTemplate varContextProof zeroContextProof succContextProof binaryContextProof

def TermSourceData.profileStep (d:TermSourceData)(P:TermContextProfile):PR 3 :=
  let o:=sourceO (P.source pParam)
  let e:=sourceE (P.source pParam)
  let n:=sourceN (P.source pParam)
  let f:=P.data pParam
  let g:=P.context o e n f
  let V:=varContextProof d.varGraph d.varCert o e g pA (P.project o e n f pA)
  let Z:=zeroContextProof d.zeroGraph d.zeroCert o e g
  let U:=succContextProof d.succGraph d.succCert o e g pA (pLook pA)
  let B:=fun mul=>binaryContextProof mul (d.binaryGraph mul) (d.binCert mul) (d.arithCert mul)
    o e g pL pR (pLook pL) (pLook pR)
  chooseZero pK V (eqIf pK (constant 1) Z (eqIf pK (constant 2) U
    (eqIf pK (constant 3) (B false) (eqIf pK (constant 4) (B true) .zero))))

def TermSourceData.step (d:TermSourceData):PR 3 :=d.profileStep .full
def TermSourceData.profileCourse (d:TermSourceData)(P:TermContextProfile):PR 2:=paramCoursePR (d.profileStep P)
def TermSourceData.course (d:TermSourceData):PR 2:=d.profileCourse .full

omit [Aperture.PRA.Model M] in
theorem packLive (P:TermContextProfile)(o e n f:M):
    P.packM o e n (P.liveData f)=P.packM o e n f:=by cases P <;> rfl

theorem varCtorRead {k:Nat}(i:PR k)(v:Fin k→M):
    eval (PR.comp varCtorPR (fun _=>i)) v=pairN Z (eval i v):=by
  unfold varCtorPR termTag
  simp only [Equations.comp,pairE,constE,Equations.proj]
  rfl
theorem zeroCtorRead {k:Nat}(v:Fin k→M):
    eval (PR.comp zeroCtorPR (fun _=>.zero)) v=pairN (lit 1) Z:=by
  unfold zeroCtorPR termTag
  simp only [Equations.comp,pairE,constE,Equations.proj,Equations.zero]
theorem succCtorRead {k:Nat}(a:PR k)(v:Fin k→M):
    eval (PR.comp succCtorPR (fun _=>a)) v=pairN (lit 2) (eval a v):=by
  unfold succCtorPR termTag
  simp only [Equations.comp,pairE,constE,Equations.proj]
theorem binaryCtorRead {k:Nat}(mul:Bool)(a b:PR k)(v:Fin k→M):
    eval (PR.comp (binaryCtorPR mul) (args2 a b)) v=pairN (lit (if mul then 4 else 3)) (pairN (eval a v) (eval b v)):=by
  unfold binaryCtorPR termTag
  simp only [Equations.comp,pairE,constE,Equations.proj,args2,Fin.cases_zero,Fin.cases_succ]
  rfl

-- The model course is verified by literal strong quantifier-free induction.
theorem profileTermCourseValid (d:TermSourceData)(P:TermContextProfile)(hd:d.Valid)(o e n f t:M)
    (hb:d.Bounded o)(he:LowTerm (.proj 0:PR 2) (.proj 1) (push o (push e Fin.elim0)))
    (hn:n≤ₚo)(ht:at1 termHeightPR t≠Z)(hlt:t<ₚn)
    (hSupport:SupportOk P.maskPR n t (P.liveData f)):
    VProof (at2 (d.profileCourse P) t (P.packM o e n f)) (at2 (profileTermTarget P) t (P.packM o e n f)) := by
  obtain ⟨hv,hz,hs,hbin,hvc,hzc,hsc,hbc,hac⟩:=hd
  obtain ⟨bv,bz,bs,bb,bvc,bzc,bsc,bbc,bac⟩:=hb
  let param:=P.packM o e n f
  have all:∀ t:M,at1 termHeightPR t≠Z→t<ₚn→SupportOk P.maskPR n t (P.liveData f)→
      VProof (at2 (d.profileCourse P) t param) (at2 (profileTermTarget P) t param):=by
    apply strongQF (fun t=>at1 termHeightPR t≠Z→t<ₚn→SupportOk P.maskPR n t (P.liveData f)→VProof (at2 (d.profileCourse P) t param) (at2 (profileTermTarget P) t param))
      (by unfold VProof SupportOk LTh LEq;pra_matrix)
    intro t ih ht hlt hSupport
    have support:=(supportCheckExact _ _ _ _).mp hSupport
    let v:=pRow (d.profileStep P) t param
    let oP:=sourceO (P.source pParam)
    let eP:=sourceE (P.source pParam)
    let nP:=sourceN (P.source pParam)
    let fP:=P.data pParam
    let g:=P.context oP eP nP fP
    obtain ⟨ho,heq,hnq,hf⟩:=profileFields P pParam v o e n f (rowParam _ _ _)
    have hT:eval pI v=t:=rowI _ _ _
    have helow:LowTerm oP eP v:=by
      obtain ⟨ha,hb⟩:=he
      rw [Equations.proj] at ha
      refine ⟨heq.symm ▸ ha,fun y hy=>?_⟩
      rw [heq]
      simp only [Equations.proj] at hb
      rw [ho] at hy
      exact hb y hy
    have ht' : at1 termHeightPR (eval pI v)≠Z:=hT.symm ▸ ht
    have target:=profileTargetRead P oP pI eP nP fP v helow.1 ht'
    rw [ho,heq,hnq,hT,hf,packLive] at target
    have hg:=profileContextValid P oP eP nP fP v helow.1
    have hcanon:VTerm (eval (canonT pI) v):=by rw [canonTE,hT];exact (canonTValid _).mpr ht
    -- Local equality of the output graph and the required canonical source term.
    have transfer (a u:PR 3)(ha:eval a v=t)(hu:VTerm (eval u v))
        (eq:eval u v=eval (canonT pI) v):
        eval (mkImp g (termGraph oP a eP u)) v=at2 (profileTermTarget P) t param:=by
      rw [target]
      apply impCodeCongr
      · rfl
      · apply termGraphCongr _ _ _ _ _ _ _ _ _ helow.1 helow.1 hu hcanon rfl (ha.trans hT.symm) rfl eq
    unfold TermSourceData.profileCourse
    rw [paramCourseExact]
    change VProof (eval (d.profileStep P) v) _
    rcases sourceTermShape t ht with ⟨i,eq,hi⟩|eq|⟨a,eq,ha,hah⟩|⟨mul,a,b,eq,ha,hb,hah,hbh⟩
    · have hk:eval pK v=Z:=by unfold v;rw [eq,rowPK]
      have hx:eval pA v=i:=by unfold v;rw [eq,rowPA]
      have hix:eval pA v<ₚeval nP v:=by rw [hx,hnq];exact leTrans (leSucc hi) hlt
      have hactive:at2 P.maskPR (eval pA v) (eval fP v)≠Z:=by
        rw [hx,hf]
        apply support i (leTrans (leSucc hi) hlt)
        rw [eq,varVar,ite_eq_left rfl]
        exact Equations.nz _
      have proj:=profileProjectionValid P oP eP nP fP pA v helow.1 hix hactive
      have h:=varContextProofValid d.varGraph d.varCert oP eP g pA (P.project oP eP nP fP pA) v hv (ho.symm ▸ bv) hvc
        (ho.symm ▸ bvc) helow (by rw [hx,ho];exact leTrans (leTrans hi (leTrans (leStep _) hlt)) hn) hg proj
      have hpr:eval (PR.comp varCtorPR (fun _=>pA)) v=t:=by rw [varCtorRead,hx,eq]
      have heq':eval (mkVar pA) v=eval (canonT pI) v:=by
        apply canonicalTermEq (validVar _ _) hcanon
        rw [rawVar,canonTE,sndPair,hT,hx,eq]
        rfl
      rw [transfer _ _ hpr (validVar _ _) heq'] at h
      unfold TermSourceData.profileStep
      rw [chooseE,hk,condZ]
      exact h
    · have hk:eval pK v=lit 1:=by unfold v;rw [eq,rowPK]
      have h:=zeroContextProofValid d.zeroGraph d.zeroCert oP eP g v hz (ho.symm ▸ bz) hzc (ho.symm ▸ bzc) helow hg
      have hpr:eval (PR.comp zeroCtorPR (fun _=>.zero)) v=t:=by rw [zeroCtorRead,eq]
      have heq':eval (mkZero:PR 3) v=eval (canonT pI) v:=by
        apply canonicalTermEq (validZero _) hcanon
        rw [rawZero,canonTE,sndPair,hT,eq]
      rw [transfer _ _ hpr (validZero _) heq'] at h
      unfold TermSourceData.profileStep
      rw [chooseE,hk,condNZ (litNZ _ (by decide)),eqIfSame]
      · exact h
      · rw [hk,constE]
    · have hk:eval pK v=lit 2:=by unfold v;rw [eq,rowPK]
      have hx:eval pA v=a:=by unfold v;rw [eq,rowPA]
      have prior:eval (pLook pA) v=at2 (d.profileCourse P) a param:=by
        unfold v TermSourceData.profileCourse;rw [eq,paramLookA _ _ _ _ (litNZ _ (by decide))]
      have hltA:a<ₚn:=leTrans ha (leTrans (leStep _) hlt)
      have hu:LowTerm oP (canonT pA) v:=lowCanonTerm _ _ v (hx.symm ▸ hah) (by rw [hx,ho];exact leTrans (leTrans (leStep _) hltA) hn)
      have sa:SupportOk P.maskPR n a (P.liveData f):=by
        apply (supportCheckExact _ _ _ _).mpr
        intro i hi hvar
        apply support i hi
        rw [eq,varSucc];exact hvar
      have hc:=ih a ha hah hltA sa
      have er:=profileTargetRead P oP pA eP nP fP v helow.1 (hx.symm ▸ hah)
      rw [ho,hx,heq,hnq,hf,packLive] at er
      have hchild:VProof (eval (pLook pA) v) (eval (termSourceGoal oP pA eP g) v):=by rw [prior,←er];exact hc
      have h:=succContextProofValid d.succGraph d.succCert oP eP g pA (pLook pA) v hs (ho.symm ▸ bs) hsc (ho.symm ▸ bsc) helow hu hg hchild
      have hpr:eval (PR.comp succCtorPR (fun _=>pA)) v=t:=by rw [succCtorRead,hx,eq]
      have heq':eval (mkSucc (canonT pA)) v=eval (canonT pI) v:=by
        apply canonicalTermEq (validSucc _ _ hu.1) hcanon
        rw [rawSucc,canonTE,canonTE,sndPair,sndPair,hT,hx,eq]
      rw [transfer _ _ hpr (validSucc _ _ hu.1) heq'] at h
      unfold TermSourceData.profileStep
      rw [chooseE,hk,condNZ (litNZ _ (by decide)),eqIfE',hk,constE]
      simp only [litEqM,show (2:Nat)≠1 by decide,ite_false]
      rw [eqIfSame]
      · exact h
      · rw [hk,constE]
    · have hK:(lit (if mul then 4 else 3):M)≠Z:=litNZ _ (by cases mul <;> decide)
      have hk:eval pK v=lit (if mul then 4 else 3):=by unfold v;rw [eq,rowPK]
      have hx:eval pL v=a:=by unfold v;rw [eq,rowPL]
      have hy:eval pR v=b:=by unfold v;rw [eq,rowPR]
      have pra:eval (pLook pL) v=at2 (d.profileCourse P) a param:=by
        unfold v TermSourceData.profileCourse;rw [eq,paramLookL _ _ _ _ _ hK]
      have prb:eval (pLook pR) v=at2 (d.profileCourse P) b param:=by
        unfold v TermSourceData.profileCourse;rw [eq,paramLookR _ _ _ _ _ hK]
      have hltA:a<ₚn:=leTrans ha (leTrans (leStep _) hlt)
      have hltB:b<ₚn:=leTrans hb (leTrans (leStep _) hlt)
      have hu:LowTerm oP (canonT pL) v:=lowCanonTerm _ _ v (hx.symm ▸ hah) (by rw [hx,ho];exact leTrans (leTrans (leStep _) hltA) hn)
      have hw:LowTerm oP (canonT pR) v:=lowCanonTerm _ _ v (hy.symm ▸ hbh) (by rw [hy,ho];exact leTrans (leTrans (leStep _) hltB) hn)
      have sa:SupportOk P.maskPR n a (P.liveData f):=by
        apply (supportCheckExact _ _ _ _).mpr
        intro i hi hvar
        apply support i hi
        rw [eq,varBinary _ _ _ _ (by cases mul <;> simp),condNZ hvar]
        exact Equations.nz _
      have sb:SupportOk P.maskPR n b (P.liveData f):=by
        apply (supportCheckExact _ _ _ _).mpr
        intro i hi hvar
        apply support i hi
        rw [eq,varBinary _ _ _ _ (by cases mul <;> simp)]
        by_cases ha:at2 varPR a i=Z
        · rw [ha,condZ];exact hvar
        · rw [condNZ ha];exact Equations.nz _
      have ca:=ih a ha hah hltA sa
      have cb:=ih b hb hbh hltB sb
      have era:=profileTargetRead P oP pL eP nP fP v helow.1 (hx.symm ▸ hah)
      have erb:=profileTargetRead P oP pR eP nP fP v helow.1 (hy.symm ▸ hbh)
      rw [ho,hx,heq,hnq,hf,packLive] at era
      rw [ho,hy,heq,hnq,hf,packLive] at erb
      have hca:VProof (eval (pLook pL) v) (eval (termSourceGoal oP pL eP g) v):=by rw [pra,←era];exact ca
      have hcb:VProof (eval (pLook pR) v) (eval (termSourceGoal oP pR eP g) v):=by rw [prb,←erb];exact cb
      have h:=binaryContextProofValid mul (d.binaryGraph mul) (d.binCert mul) (d.arithCert mul) oP eP g pL pR (pLook pL) (pLook pR) v
        (hbin mul) (ho.symm ▸ bb mul) (hbc mul) (ho.symm ▸ bbc mul) (hac mul) (ho.symm ▸ bac mul) helow hu hw hg hca hcb
      have hpr:eval (PR.comp (binaryCtorPR mul) (args2 pL pR)) v=t:=by rw [binaryCtorRead,hx,hy,eq]
      let out:=arithmeticOutput mul (canonT pL) (canonT pR)
      have hout:VTerm (eval out v):=by cases mul <;> first | exact validAdd _ _ _ hu.1 hw.1 | exact validMul _ _ _ hu.1 hw.1
      have heq':eval out v=eval (canonT pI) v:=by
        apply canonicalTermEq hout hcanon
        cases mul
        · unfold out arithmeticOutput;rw [ite_eq_right (by decide),rawAdd,canonTE,canonTE,canonTE,sndPair,sndPair,sndPair,hT,hx,hy,eq];rfl
        · unfold out arithmeticOutput;rw [ite_eq_left (by decide),rawMul,canonTE,canonTE,canonTE,sndPair,sndPair,sndPair,hT,hx,hy,eq];rfl
      rw [transfer _ _ hpr hout heq'] at h
      unfold TermSourceData.profileStep
      rw [chooseE,hk,condNZ hK,eqIfE',hk,constE]
      cases mul <;> simp only [Bool.false_eq_true,ite_false,ite_true,litEqM,show (3:Nat)≠1 by decide,show (4:Nat)≠1 by decide]
      · rw [eqIfE',hk,constE];simp only [Bool.false_eq_true,ite_false,litEqM,show (3:Nat)≠2 by decide];rw [eqIfSame]
        · exact h
        · rw [hk,constE];rfl
      · rw [eqIfE',hk,constE];simp only [ite_true,litEqM,show (4:Nat)≠2 by decide]
        rw [eqIfE',hk,constE];simp only [ite_true,litEqM,show (4:Nat)≠3 by decide]
        rw [eqIfSame]
        · exact h
        · rw [hk,constE];rfl
  exact all t ht hlt hSupport

theorem termCourseValid (d:TermSourceData)(hd:d.Valid)(o e n t:M)
    (hb:d.Bounded o)(he:LowTerm (.proj 0:PR 2) (.proj 1) (push o (push e Fin.elim0)))
    (hn:n≤ₚo)(ht:at1 termHeightPR t≠Z)(hlt:t<ₚn):
    VProof (at2 d.course t (pairN o (pairN e n))) (at2 termTarget t (pairN o (pairN e n))) := by
  exact profileTermCourseValid d .full hd o e n Z t hb he hn ht hlt (supportFull _ _ _)
theorem fullProfileStepExact (d:TermSourceData):d.step = (
  let o:=sourceO pParam
  let e:=sourceE pParam
  let n:=sourceN pParam
  let V:=varSourceProof d.varGraph d.varCert o e n pA
  let Z:=zeroSourceProof d.zeroGraph d.zeroCert o e n
  let U:=succSourceProof d.succGraph d.succCert o e n pA (pLook pA)
  let B:=fun mul=>binarySourceProof mul (d.binaryGraph mul) (d.binCert mul) (d.arithCert mul)
    o e n pL pR (pLook pL) (pLook pR)
  chooseZero pK V (eqIf pK (constant 1) Z (eqIf pK (constant 2) U
    (eqIf pK (constant 3) (B false) (eqIf pK (constant 4) (B true) .zero))))) := by
  simp only [TermSourceData.step,TermSourceData.profileStep,TermContextProfile.source,TermContextProfile.data,TermContextProfile.context,TermContextProfile.project,varSourceProof,zeroSourceProof,succSourceProof,binarySourceProof]

theorem fullProfileTargetExact : profileTermTarget .full=termTarget:=rfl
#print axioms profileTermCourseValid
#print axioms fullProfileStepExact
#print axioms termCourseValid
end PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
