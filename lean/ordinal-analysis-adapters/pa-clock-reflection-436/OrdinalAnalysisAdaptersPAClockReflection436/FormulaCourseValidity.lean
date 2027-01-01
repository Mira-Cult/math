import OrdinalAnalysisAdaptersPAClockReflection436.FormulaCourseCode
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 26000000
set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Course Aperture.PRA.Packed.Course.ParamRow Aperture.Bridge Aperture.Code
open PALogic.Schematic.Numeric
open PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.NumericSyntax (termHeightPR formHeightPR varPR)
open PALogic.Spec.PA.Certificate.NumericalCheck.Model PALogic.Spec.PA.Certificate.NumericalCheck
open Aperture.Graded.ArrowFloor.Candidate (args3)
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Aperture.PRA.Model M] {k:Nat}
attribute [local irreducible] maskedFormulaGoal maskedContext maskedAtomProof maskedBinaryProof maskedExistsProof maskedAllProof

/-- Every actual accepted numerical receipt (truth bit arbitrary)
compiles to a literal original PA proof of its masked source truth
implication. The induction is strong quantifier-free induction over
the actual strictly smaller receipt indices, not a host proof search. -/
theorem formulaCourseValid (d:FormulaSourceData)(o n a y r:M)
    (hd:d.Valid)(hb:d.Bounded o)
    (hn:n≤ₚo)(ha:a≤ₚo)(hy:y≤ₚo)(hna:n≤ₚa)(hny:n≤ₚy)(hay:y≠a)
    (hr:acceptedM r)(hf:at1 (form I) r<ₚn):
    VProof (at2 d.course r (pairN (pairN o n) (pairN a y)))
      (at2 formulaCourseTarget r (pairN (pairN o n) (pairN a y))) := by
  let param:=pairN (pairN o n) (pairN a y)
  have all:∀ r:M,acceptedM r→at1 (form I) r<ₚn→VProof (at2 d.course r param) (at2 formulaCourseTarget r param):=by
    apply strongQF (fun r=>acceptedM r→at1 (form I) r<ₚn→VProof (at2 d.course r param) (at2 formulaCourseTarget r param))
      (by unfold acceptedM VProof LTh LEq;pra_matrix)
    intro r ih hr hf
    let v:=pRow d.step r param
    let oP:=formulaO pParam
    let nP:=formulaN pParam
    let aP:=formulaA pParam
    let yP:=formulaY pParam
    let eP:=mkVar aP
    obtain ⟨ho,hn',ha',hy',hi⟩:=formulaCourseFieldRead d o n a y r
    have ho':eval oP v=o:=ho
    have hnp:eval nP v=n:=hn'
    have hap:eval aP v=a:=ha'
    have hyp:eval yP v=y:=hy'
    have he:LowTerm oP eP v:=lowVar _ _ _ (by rw [hap,ho'];exact ha)
    have hnO:eval nP v≤ₚeval oP v:=by rw [hnp,ho'];exact hn
    have hAO:eval aP v≤ₚeval oP v:=by rw [hap,ho'];exact ha
    have hYO:eval yP v≤ₚeval oP v:=by rw [hyp,ho'];exact hy
    have hnA:eval nP v≤ₚeval aP v:=by rw [hnp,hap];exact hna
    have hnY:eval nP v≤ₚeval yP v:=by rw [hnp,hyp];exact hny
    have hAY:eval yP v≠eval aP v:=by rw [hyp,hap];exact hay
    have target (f:PR 3)(r':M)(eq:eval f v=at1 (form I) r'):
        eval (maskedFormulaGoal oP f eP nP) v=at2 formulaCourseTarget r' param:=by
      let w:=push r' (push param Fin.elim0)
      let op:PR 2:=formulaO (.proj 1)
      let np:PR 2:=formulaN (.proj 1)
      let ap:PR 2:=formulaA (.proj 1)
      let fp:PR 2:=formAt (.proj 0)
      have hp:eval (.proj 1:PR 2) w=param:=by rw [Equations.proj];rfl
      have hoo:eval op w=o:=by simp only [op,formulaO,oneE,hp,param,fE,fstPair]
      have hnn:eval np w=n:=by simp only [np,formulaN,oneE,hp,param,fE,gE,fstPair,sndPair]
      have haa:eval ap w=a:=by simp only [ap,formulaA,oneE,hp,param,fE,gE,fstPair,sndPair]
      have hff:eval fp w=at1 (form I) r':=by unfold fp;rw [formAtRead,Equations.proj];rfl
      change eval (maskedFormulaGoal oP f eP nP) v=eval (maskedFormulaGoal op fp (mkVar ap) np) w
      apply maskedFormulaGoalCross _ _ _ _ _ _ _ _ _ _ (ho'.trans hoo.symm) (eq.trans hff.symm) ?_ (hnp.trans hnn.symm) he.1
      unfold eP
      simp only [mkVar,canonTE,var,taggedModel,hap,haa]
    have prior (j:PR 3)(t:M)(hj:eval j v=t)(ht:t<ₚr)(hacc:acceptedM t)(hsize:at1 (form I) t<ₚn):
        VProof (eval (pLook j) v) (eval (maskedFormulaGoal oP (formAt j) eP nP) v):=by
      rw [target _ t (by rw [formAtRead,hj])]
      have hx:=paramPrior d.step r param j (by change eval j v<ₚr;rw [hj];exact ht)
      change eval (pLook j) v=at2 d.course (eval j v) param at hx
      rw [hx,hj]
      exact ih t ht hacc hsize
    have syn (j:PR 3)(t:M)(hj:eval j v=t)(hacc:acceptedM t):
        acceptedM (eval (one syntaxRootPR j) v) ∧ at1 (mode I) (eval (one syntaxRootPR j) v)=Z ∧
          at1 (form I) (eval (one syntaxRootPR j) v)=eval (formAt j) v:=by
      rw [oneE,hj,formAtRead,hj]
      exact ⟨syntaxRootAccepted _ hacc,syntaxRootMode _,syntaxRootForm _⟩
    unfold FormulaSourceData.course
    rw [paramCourseExact]
    change VProof (eval d.step v) _
    rcases acceptedShape r hr with ⟨l,s,t,u,htag,hpay,hform,ht,hu⟩|
      ⟨b,j,k,htag,hpay,hform,jl,ja,kl,ka⟩|
      ⟨x,w,j,htag,hpay,hform,jl,ja⟩|
      ⟨x,b,j,rows,htag,hpay,hform,ht,fr,jl,ja⟩
    · have htag':eval formTag v=lit (atomTag l s):=by unfold v;rw [formTagRead,htag]
      have hl:eval formLeft v=t:=by unfold v;rw [formLeftRead,hpay,fstPair]
      have hright:eval formRight v=u:=by unfold v;rw [formRightRead,hpay,sndPair]
      have bd:=atomRawBounds l s t u
      have htn:t<ₚn:=ltOfLELT bd.1 (hform ▸ hf)
      have hun:u<ₚn:=ltOfLELT bd.2 (hform ▸ hf)
      obtain ⟨hctor,hbridge,hlaw⟩:=hd.2.2.1 l s
      obtain ⟨bctor,bbridge,blaw⟩:=hb.2.2.1 l s
      have hproof:=maskedAtomProofValid d.allData.terms l s (d.atomCtor l s) d.allData.height
        (d.atomBridge l s) (d.atomLaw l s) oP eP nP formLeft formRight v hd.1.2.2.2.2.2.1
        (ho'.symm ▸ hb.1.2.2.2.2.2.1) hctor (ho'.symm ▸ bctor) hd.1.2.2.1
        (ho'.symm ▸ hb.1.2.2.1) hbridge (ho'.symm ▸ bbridge) hlaw (ho'.symm ▸ blaw)
        he hnO (by rw [hl];exact fun e=>noSuccZ _ (e ▸ ht)) (by rw [hl,hnp];exact htn)
        (by rw [hright];exact fun e=>noSuccZ _ (e ▸ hu)) (by rw [hright,hnp];exact hun)
      have hf':eval (PR.comp (atomCtorPR l s) (args2 formLeft formRight)) v=at1 (form I) r:=by rw [atomCtorRead,hl,hright,hform]
      rw [target _ r hf'] at hproof
      rw [stepAtomRead _ _ _ _ htag'];exact hproof
    · have htag':eval formTag v=lit (if b then 5 else 4):=by unfold v;rw [formTagRead,htag]
      have hl:eval formLeft v=j:=by unfold v;rw [formLeftRead,hpay,fstPair]
      have hright:eval formRight v=k:=by unfold v;rw [formRightRead,hpay,sndPair]
      have bd:=binaryRawBounds b (at1 (form I) j) (at1 (form I) k)
      have jn:at1 (form I) j<ₚn:=ltOfLELT bd.1 (hform ▸ hf)
      have kn:at1 (form I) k<ₚn:=ltOfLELT bd.2 (hform ▸ hf)
      have hj:=prior formLeft j hl jl ja jn
      have hk:=prior formRight k hright kl ka kn
      obtain ⟨sja,sjm,sjf⟩:=syn formLeft j hl ja
      obtain ⟨ska,skm,skf⟩:=syn formRight k hright ka
      have hproof:=maskedBinaryProofValid b (d.binaryCtor b) d.allData.syntaxData d.allData.syntaxCert (d.binaryLaw b)
        oP eP nP (formAt formLeft) (formAt formRight) (one syntaxRootPR formLeft) (one syntaxRootPR formRight)
        (pLook formLeft) (pLook formRight) v (hd.2.2.2 b).1 (ho'.symm ▸ (hb.2.2.2 b).1)
        hd.1.2.2.2.2.1 (ho'.symm ▸ hb.1.2.2.2.2.1) hd.1.2.2.2.2.2.2.2.2.1
        (ho'.symm ▸ hb.1.2.2.2.2.2.2.2.2.1) (hd.2.2.2 b).2 (fun s=>ho'.symm ▸ (hb.2.2.2 b).2 s)
        he (by rw [formAtRead,hl];exact acceptedFormHeight _ ja)
        (by rw [formAtRead,hright];exact acceptedFormHeight _ ka)
        sja sjm sjf ska skm skf hj hk
      have hf':eval (PR.comp (binCtorPR b) (args2 (formAt formLeft) (formAt formRight))) v=at1 (form I) r:=by rw [binCtorRead,formAtRead,formAtRead,hl,hright,hform]
      rw [target _ r hf'] at hproof
      rw [stepBinaryRead _ _ _ htag'];exact hproof
    · have htag':eval formTag v=lit 6:=by unfold v;rw [formTagRead,htag]
      have hl:eval formLeft v=x:=by unfold v;rw [formLeftRead,hpay,fstPair]
      have hc:eval formExChild v=j:=by unfold formExChild v;rw [oneE,formRightRead,hpay,sndPair,gE,sndPair]
      change at1 (form I) r=exRawM x (at1 (form I) j) at hform
      have bd:=exRawBounds x (at1 (form I) j)
      have jn:at1 (form I) j<ₚn:=ltOfLELT bd.2 (hform ▸ hf)
      have xn:x<ₚn:=ltOfLELT bd.1 (hform ▸ hf)
      have hj:=prior formExChild j hc jl ja jn
      have hf':eval (PR.comp exCtorPR (args2 formLeft (formAt formExChild))) v=at1 (form I) r:=by rw [exCtorRead,hl,formAtRead,hc,hform]
      have hproof:=maskedExistsProofValid d.existsData oP nP formLeft (formAt formExChild) aP yP (pLook formExChild)
        v hd.2.1 (ho'.symm ▸ hb.2.1) hnO hAO hYO hnA hnY hAY (by rw [hl,hnp];exact xn)
        (by rw [formAtRead,hc];exact acceptedFormHeight _ ja) (by rw [formAtRead,hc,hnp];exact jn)
        (by rw [hf',hnp];exact hf) hj
      rw [target _ r hf'] at hproof
      rw [stepExistsRead _ _ htag'];exact hproof
    · have htag':eval formTag v=lit 7:=by unfold v;rw [formTagRead,htag]
      have hl:eval formLeft v=x:=by unfold v;rw [formLeftRead,hpay,fstPair]
      have hbound:eval formAllBound v=b:=by unfold formAllBound v;rw [oneE,formRightRead,hpay,sndPair,fE,fstPair]
      have hc:eval formAllChild v=j:=by unfold formAllChild v;rw [oneE,oneE,formRightRead,hpay,sndPair,gE,sndPair,fE,fstPair]
      have bd:=allRawBounds x b (at1 (form I) j)
      have xn:x<ₚn:=ltOfLELT bd.1 (hform ▸ hf)
      have bn:b<ₚn:=ltOfLELT bd.2.1 (hform ▸ hf)
      have jn:at1 (form I) j<ₚn:=ltOfLELT bd.2.2 (hform ▸ hf)
      have hj:=prior formAllChild j hc jl ja jn
      obtain ⟨sa,sm,sf⟩:=syn formAllChild j hc ja
      have hf':eval (PR.comp allCtorPR (args3 formLeft formAllBound (formAt formAllChild))) v=at1 (form I) r:=by rw [allCtorRead,hl,hbound,formAtRead,hc,hform]
      have hproof:=maskedAllProofValid d.allData oP nP formLeft formAllBound (formAt formAllChild) aP yP
        (one syntaxRootPR formAllChild) (pLook formAllChild) v hd.1 (ho'.symm ▸ hb.1)
        hnO hAO hYO hnA hnY hAY (by rw [hl,hnp];exact xn)
        (by rw [hbound];exact fun e=>noSuccZ _ (e ▸ ht)) (by rw [hbound,hnp];exact bn)
        (by rw [hbound,hl];exact fr) (by rw [formAtRead,hc];exact acceptedFormHeight _ ja)
        (by rw [formAtRead,hc,hnp];exact jn) (by rw [hf',hnp];exact hf) sa sm sf hj
      rw [target _ r hf'] at hproof
      rw [stepAllRead _ _ htag'];exact hproof
  exact all r hr hf
#print axioms formulaCourseValid
end PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
