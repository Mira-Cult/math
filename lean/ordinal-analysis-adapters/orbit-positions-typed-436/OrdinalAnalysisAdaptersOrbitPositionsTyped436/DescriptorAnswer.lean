import OrdinalAnalysisAdaptersOrbitPositionsTyped436.DescriptorSemantics
set_option autoImplicit false
namespace NativeLongAsk.IterativeCollapseTerms
open NativeLazyReceipt NativeQuery.NativeSelectedSemantics
open OrderPotential OrderFormation OrderGradedTyping IterativeCollapseTypes
open NativeLongAsk.ParametricPR.Typed
variable {g : Nat}

def descLeafHandler : Tm g [] [] (.arr CN Desc) :=
  Tm.lam (cnGraded _ _) (descMk (Tm.var 0 rfl (cnGraded _ _)) (cn 0) (cn 0) zeroFn zeroFn)
def descSuccHandler : Tm g [] [] (arrows [CN,Desc] Desc) :=
  Tm.lam (cnGraded _ _) (Tm.lam (descG _ _) (descMk (Tm.var 1 rfl (cnGraded _ _)) (cn 1)
    (descTag (Tm.var 0 rfl (descG _ _))) zeroFn zeroFn))
def descLimitHandler : Tm g [] [] (arrows [CN,.arr CN CN,.arr CN Desc] Desc) := by
  let K:=Ty.arr CN CN
  let F:=Ty.arr CN Desc
  have hK:=Graded.arr (cnGraded g []) (cnGraded g [])
  have hF:=Graded.arr (cnGraded g []) (descG g [])
  let C:List Ty:=[F,K,CN]
  let tag : Tm g [] C CN:=Tm.var 2 rfl (cnGraded _ _)
  let cover : Tm g [] C K:=Tm.var 1 rfl hK
  let child : Tm g [] C F:=Tm.var 0 rfl hF
  let seq : Tm g [] C K:=Tm.lam (cnGraded _ _) (descTag ((child.weak CN).app (Tm.var 0 rfl (cnGraded _ _))))
  exact Tm.lam (cnGraded _ _) (Tm.lam hK (Tm.lam hF (descMk tag (cn 2) (cn 0) seq cover)))

def rawZeroFn : Term := .lam CN (NativeLongAsk.numeral 0)
def rawDescSeq (f : Term) : Term :=
  .lam CN (descTagRaw (.app (f.ren (·+1)) (.var 0)))

theorem descMkTerm {Δ : List Kind} {Γ : List Ty}
    (tag k prev : Tm g Δ Γ CN) (child cover : Tm g Δ Γ (.arr CN CN)) :
    (descMk tag k prev child cover).term=rawDescMk tag.term k.term prev.term child.term cover.term := by
  exact rawRecordTerm (.cons tag (.cons k (.cons prev (.cons child (.cons cover .nil))))) (descFieldsG _ _)

theorem descTagTerm {Δ : List Kind} {Γ : List Ty} (d : Tm g Δ Γ Desc) :
    (descTag d).term=descTagRaw d.term := by
  exact rawProjectTerm d (.first CN [CN,CN,.arr CN CN,.arr CN CN]) (descFieldsG _ _)

theorem descLeafHandlerTerm : (descLeafHandler (g:=g)).term=.lam CN
    (rawDescMk (.var 0) (NativeLongAsk.numeral 0) (NativeLongAsk.numeral 0) rawZeroFn rawZeroFn) := by
  unfold descLeafHandler
  change Term.lam CN _ = _
  rw [descMkTerm,cnTerm]
  rfl

theorem descSuccHandlerTerm : (descSuccHandler (g:=g)).term=.lam CN (.lam Desc
    (rawDescMk (.var 1) (NativeLongAsk.numeral 1) (descTagRaw (.var 0)) rawZeroFn rawZeroFn)) := by
  unfold descSuccHandler
  change Term.lam CN (.lam Desc _) = _
  rw [descMkTerm,cnTerm,descTagTerm]
  rfl

theorem descLimitHandlerTerm : (descLimitHandler (g:=g)).term=.lam CN (.lam (.arr CN CN)
    (.lam (.arr CN Desc) (rawDescMk (.var 2) (NativeLongAsk.numeral 2) (NativeLongAsk.numeral 0)
      (rawDescSeq (.var 0)) (.var 1)))) := by
  unfold descLimitHandler
  change Term.lam CN (.lam (.arr CN CN) (.lam (.arr CN Desc) _)) = _
  rw [descMkTerm,cnTerm,cnTerm]
  rfl

theorem rawDescSeqSub (t : Term) (f : Nat→Term) :
    (rawDescSeq t).sub f=rawDescSeq (t.sub f) := by
  simp only [rawDescSeq,Term.sub,descTagRaw,rawProjectSub _ _ _ _ _ (by decide : 4<DescFields.length),
    termSubLift]
  rfl

theorem rawDescSeqRep (f : Term) (children : Nat→Decorated)
    (h : ∀ n u,NumRep n u→DescRep (children n) (.app f u)) :
    MaskRep (fun n=>(children n).tag) (rawDescSeq f) := by
  intro n u hu
  obtain ⟨v,hv,vr⟩:=hu
  have e:=silentBeta CN (descTagRaw (.app (f.ren (·+1)) (.var 0))) vr.1
  unfold Term.plug at e
  simp only [descTagRaw,rawProjectSub _ _ _ _ _ (by decide : 4<DescFields.length),
    Term.sub,termSubRen,termSubId] at e
  exact numRepPrefix (silentTrans (silentAppR hv (.lam _ _)) e) (h n v ⟨v,.refl _,vr⟩).fields.1

theorem DescRep.after {d : Decorated} {t u : Term} (h : Silent t u) (r : DescRep d t) : DescRep d u := by
  obtain ⟨v,he,hv,hr⟩:=r
  exact ⟨v,silentCancel h he hv,hv,hr⟩

theorem descCallbackValue (f : Term) (children : Nat→Decorated)
    (h : ∀ n u,NumRep n u→DescRep (children n) (.app f u)) :
    ∃ v,Silent f v ∧ Value v ∧ ∀ n u,NumRep n u→DescRep (children n) (.app v u) := by
  obtain ⟨z,hz,vz,rz⟩:=h 0 _ (canonicalNumRep 0)
  obtain ⟨A,b,u,hf,hu,vu,hbody⟩:=silentAppToValue hz vz _ _ rfl
  exact ⟨_,hf,.lam _ _,fun n u hu=>DescRep.after (silentAppL hf u) (h n u hu)⟩

theorem descLeafLaw (a : Nat) (k : Term) (hk : NumRep a k) :
    DescRep (.leaf a) (.app (descLeafHandler (g:=g)).term k) := by
  rw [descLeafHandlerTerm]
  obtain ⟨v,he,hv⟩:=hk
  have e:=telescopePending [CN] [k] [v] (rawDescMk (.var 0) (NativeLongAsk.numeral 0)
    (NativeLongAsk.numeral 0) rawZeroFn rawZeroFn) rfl (.cons he hv.1 .nil)
  simp only [apps,lams,rawDescMkSub,Term.sub,canonicalNumeralSub,env,List.reverse_cons,
    List.reverse_nil,List.nil_append,rawZeroFn] at e
  exact DescRep.prefix e (rawDescMkRep (.leaf a) v _ _ rawZeroFn rawZeroFn
    ⟨v,.refl _,hv⟩ (canonicalNumRep 0) (canonicalNumRep 0) zeroMaskRawRep zeroMaskRawRep)

theorem descSuccLaw (a : Nat) (d : Decorated) (k r : Term) (hk : NumRep a k) (hr : DescRep d r) :
    DescRep (.succ a d) (.app (.app (descSuccHandler (g:=g)).term k) r) := by
  rw [descSuccHandlerTerm]
  obtain ⟨v,he,hv⟩:=hk
  obtain ⟨u,eu,vu,ru⟩:=hr
  have e:=telescopePending [CN,Desc] [k,r] [v,u]
    (rawDescMk (.var 1) (NativeLongAsk.numeral 1) (descTagRaw (.var 0)) rawZeroFn rawZeroFn)
    rfl (.cons he hv.1 (.cons eu vu .nil))
  simp only [apps,lams,rawDescMkSub,Term.sub,canonicalNumeralSub,env,List.reverse_cons,
    List.reverse_nil,List.nil_append,List.cons_append,rawZeroFn,descTagRaw,
    rawProjectSub _ _ _ _ _ (by decide : 4<DescFields.length)] at e
  exact DescRep.prefix e (rawDescMkRep (.succ a d) v _ (descTagRaw u) rawZeroFn rawZeroFn
    ⟨v,.refl _,hv⟩ (canonicalNumRep 1) ru.1 zeroMaskRawRep zeroMaskRawRep)

theorem descLimitLaw (a : Nat) (cover : Nat→Nat) (children : Nat→Decorated)
    (k c f : Term) (hk : NumRep a k) (hc : MaskRep cover c)
    (hf : ∀ n u,NumRep n u→DescRep (children n) (.app f u)) :
    DescRep (.limit a cover children) (.app (.app (.app (descLimitHandler (g:=g)).term k) c) f) := by
  rw [descLimitHandlerTerm]
  obtain ⟨v,he,hv⟩:=hk
  obtain ⟨c',ec,vc,rc⟩:=maskRepValue hc
  obtain ⟨f',ef,vf,rf⟩:=descCallbackValue f children hf
  have e:=telescopePending [CN,.arr CN CN,.arr CN Desc] [k,c,f] [v,c',f']
    (rawDescMk (.var 2) (NativeLongAsk.numeral 2) (NativeLongAsk.numeral 0)
      (rawDescSeq (.var 0)) (.var 1))
    rfl (.cons he hv.1 (.cons ec vc (.cons ef vf .nil)))
  simp only [apps,lams,rawDescMkSub,Term.sub,canonicalNumeralSub,env,List.reverse_cons,
    List.reverse_nil,List.nil_append,List.cons_append,rawDescSeqSub] at e
  exact DescRep.prefix e (rawDescMkRep (.limit a cover children) v _ _ (rawDescSeq f') c'
    ⟨v,.refl _,hv⟩ (canonicalNumRep 2) (canonicalNumRep 0) (rawDescSeqRep f' children rf) rc)

def descriptorAnswer (g : Nat) : JAnswer g Desc where
  kind := descG _ _
  leaf := (descLeafHandler (g:=g)).term
  succ := (descSuccHandler (g:=g)).term
  limit := (descLimitHandler (g:=g)).term
  leafValue := .lam _ _
  succValue := .lam _ _
  limitValue := .lam _ _
  rep := DescRep
  closePrefix := DescRep.prefix
  leafLaw := descLeafLaw (g:=g)
  succLaw := descSuccLaw (g:=g)
  limitLaw := descLimitLaw (g:=g)

theorem descriptorAnswerTerm (j : Tm g [] [] J) :
    (tagDescriptor j).term=(descriptorAnswer g).run j.term := by
  exact jFoldTerm j (descG g []) (.cons descLeafHandler (.cons descSuccHandler (.cons descLimitHandler .nil)))

theorem tagDescriptorRep (j : Tm g [] [] J) (d : Decorated) (h : JRep g d j.term) :
    DescRep d (tagDescriptor j).term := by
  rw [descriptorAnswerTerm]
  exact h.fold (descriptorAnswer g)

#print axioms tagDescriptorRep
end NativeLongAsk.IterativeCollapseTerms
