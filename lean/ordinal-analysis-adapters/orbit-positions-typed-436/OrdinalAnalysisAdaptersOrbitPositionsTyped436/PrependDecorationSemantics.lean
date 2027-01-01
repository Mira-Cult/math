import OrdinalAnalysisAdaptersOrbitPositionsTyped436.RawPrependSemantics
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.IterativeTreeReductions
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3000000
namespace NativeLongAsk.IterativeCollapseTerms
open IterativeCollapseTypes OrderPotential OrderFormation OrderGradedTyping NativeLazyReceipt
open NativeQuery.NativeSelectedSemantics NativeLongAsk.ParametricPR.Typed
variable {g : Nat}

def prependLeafHandler : Tm g [] [] (.arr CN J) := Tm.lam (cnGraded _ _)
  (jSucc (shiftNumeral (Tm.var 0 rfl (cnGraded _ _))) (jLeaf (cn prependBottom)))
def prependSuccHandler : Tm g [] [] (arrows [CN,J] J) := Tm.lam (cnGraded _ _) (Tm.lam (JG _ _)
  (jSucc (shiftNumeral (Tm.var 1 rfl (cnGraded _ _))) (Tm.var 0 rfl (JG _ _))))
def prependLimitHandler : Tm g [] [] (arrows [CN,.arr CN CN,.arr CN J] J) := by
  let K := Ty.arr CN CN
  let F := Ty.arr CN J
  have n := cnGraded g []
  have hk : Graded g [] K .star := .arr n n
  have hf : Graded g [] F .star := .arr n (JG _ _)
  let C := [F,K,CN]
  let a : Tm g [] C CN := Tm.var 2 rfl n
  let k : Tm g [] C K := Tm.var 1 rfl hk
  let cs : Tm g [] C F := Tm.var 0 rfl hf
  let cover := Tm.lam n ((k.weak CN).app (unshiftNumeral (Tm.var 0 rfl n)))
  exact Tm.lam n (Tm.lam hk (Tm.lam hf (jLimit (shiftNumeral a) cover cs)))

theorem prependLeafTerm : (prependLeafHandler (g:=g)).term = .lam CN (rawJSucc (rawShift (.var 0)) (rawJLeaf (numeral prependBottom))) := by
  simp only [prependLeafHandler,Tm.lam,rawJSuccTerm,rawJLeafTerm,shiftNumeralTerm,cnTerm,Tm.var]
theorem prependSuccTerm : (prependSuccHandler (g:=g)).term = .lam CN (.lam J (rawJSucc (rawShift (.var 1)) (.var 0))) := by
  simp only [prependSuccHandler,Tm.lam,rawJSuccTerm,shiftNumeralTerm,Tm.var]
theorem prependLimitTerm : (prependLimitHandler (g:=g)).term = .lam CN (.lam (.arr CN CN) (.lam (.arr CN J)
    (rawJLimit (rawShift (.var 2)) (rawPrependCover (.var 1)) (.var 0)))) := by
  simp only [prependLimitHandler,Tm.lam,rawJLimitTerm,shiftNumeralTerm,unshiftNumeralTerm,Tm.var,Tm.app,Tm.weak,Tm.rename,Term.ren,rawPrependCover]

theorem prependLeafLaw (a : Nat) (k : Term) (hk : NumRep a k) :
    JRep g (prependTree (.leaf a)) (.app (prependLeafHandler (g:=g)).term k) := by
  obtain ⟨u,hu,hvu⟩:=hk
  rw [prependLeafTerm]
  apply JRep.prefix (silentAppR hu (.lam _ _))
  have e:=silentBeta CN (rawJSucc (rawShift (.var 0)) (rawJLeaf (numeral prependBottom))) hvu.1
  have eq : (rawJSucc (rawShift (.var 0)) (rawJLeaf (numeral prependBottom))).plug u = rawJSucc (rawShift u) (rawJLeaf (numeral prependBottom)) := by
    unfold Term.plug; rw [rawJSuccSub,rawShiftSub,rawJLeafSub,canonicalNumeralSub]; rfl
  rw [eq] at e
  exact (JRep.rawSucc _ _ (rawShiftRep ⟨u,.refl _,hvu⟩) (JRep.rawLeaf _ (canonicalNumRep prependBottom))).prefix e

theorem prependSuccLaw (a : Nat) (d : Decorated) (k r : Term) (hk : NumRep a k) (hr : JRep g (prependTree d) r) :
    JRep g (prependTree (.succ a d)) (.app (.app (prependSuccHandler (g:=g)).term k) r) := by
  obtain ⟨u,hu,hvu⟩:=hk
  obtain ⟨v,hv,hvv,hrep⟩:=hr
  rw [prependSuccTerm]
  apply JRep.prefix (silentAppL (silentAppR hu (.lam _ _)) r)
  have e:=silentBeta CN (.lam J (rawJSucc (rawShift (.var 1)) (.var 0))) hvu.1
  have eq : (Term.lam J (rawJSucc (rawShift (.var 1)) (.var 0))).plug u = .lam J (rawJSucc (rawShift (u.ren (·+1))) (.var 0)) := by
    unfold Term.plug; rw [Term.sub,rawJSuccSub,rawShiftSub]; rfl
  rw [eq] at e
  apply JRep.prefix (silentAppL e r)
  apply JRep.prefix (silentAppR hv (.lam _ _))
  have e₂:=silentBeta J (rawJSucc (rawShift (u.ren (·+1))) (.var 0)) hvv
  have e₂' : (rawJSucc (rawShift (u.ren (·+1))) (.var 0)).plug v=rawJSucc (rawShift u) v := by
    unfold Term.plug; rw [rawJSuccSub,rawShiftSub,termSubRen,termSubId]; rfl
  rw [e₂'] at e₂
  exact (JRep.rawSucc _ _ (rawShiftRep ⟨u,.refl _,hvu⟩) ⟨v,.refl _,hvv,hrep⟩).prefix e₂

theorem prependLimitLaw (a : Nat) (cover : Nat→Nat) (children : Nat→Decorated) (k c f : Term) (hk : NumRep a k)
    (hc : MaskRep cover c) (hf : ∀ n u,NumRep n u→JRep g (prependTree (children n)) (.app f u)) :
    JRep g (prependTree (.limit a cover children)) (.app (.app (.app (prependLimitHandler (g:=g)).term k) c) f) := by
  obtain ⟨u,hu,hvu⟩:=hk
  obtain ⟨v,hv,hvv,hcr⟩:=maskRepValue hc
  obtain ⟨w,hw,hvw,hfr⟩:=jFamilyValue hf
  rw [prependLimitTerm]
  apply JRep.prefix (silentAppL (silentAppL (silentAppR hu (.lam _ _)) c) f)
  have e:=silentBeta CN (.lam (.arr CN CN) (.lam (.arr CN J) (rawJLimit (rawShift (.var 2)) (rawPrependCover (.var 1)) (.var 0)))) hvu.1
  have eq : (Term.lam (.arr CN CN) (.lam (.arr CN J) (rawJLimit (rawShift (.var 2)) (rawPrependCover (.var 1)) (.var 0)))).plug u =
      .lam (.arr CN CN) (.lam (.arr CN J) (rawJLimit (rawShift (u.ren (·+2))) (rawPrependCover (.var 1)) (.var 0))) := by
    unfold Term.plug; rw [Term.sub,Term.sub,rawJLimitSub,rawShiftSub,rawPrependCoverSub]; simp [Term.sub,Term.upSub,termRen_comp]; rfl
  rw [eq] at e
  apply JRep.prefix (silentAppL (silentAppL e c) f)
  apply JRep.prefix (silentAppL (silentAppR hv (.lam _ _)) f)
  have e₂:=silentBeta (.arr CN CN) (.lam (.arr CN J) (rawJLimit (rawShift (u.ren (·+2))) (rawPrependCover (.var 1)) (.var 0))) hvv
  have eq₂ : (Term.lam (.arr CN J) (rawJLimit (rawShift (u.ren (·+2))) (rawPrependCover (.var 1)) (.var 0))).plug v =
      .lam (.arr CN J) (rawJLimit (rawShift (u.ren (·+1))) (rawPrependCover (v.ren (·+1))) (.var 0)) := by
    unfold Term.plug; rw [Term.sub,rawJLimitSub,rawShiftSub,rawPrependCoverSub,termSubRen]
    have e : (fun i => Term.upSub (pop v) (i+2)) = (fun i=>Term.var (i+1)) := by funext i; rfl
    change Term.lam (.arr CN J) (rawJLimit (rawShift (u.sub (fun i=>Term.upSub (pop v) (i+2)))) (rawPrependCover (v.ren (·+1))) (.var 0)) = _
    rw [e,termSubVarRen]
  rw [eq₂] at e₂
  apply JRep.prefix (silentAppL e₂ f)
  apply JRep.prefix (silentAppR hw (.lam _ _))
  have e₃:=silentBeta (.arr CN J) (rawJLimit (rawShift (u.ren (·+1))) (rawPrependCover (v.ren (·+1))) (.var 0)) hvw
  have eq₃ : (rawJLimit (rawShift (u.ren (·+1))) (rawPrependCover (v.ren (·+1))) (.var 0)).plug w =
      rawJLimit (rawShift u) (rawPrependCover v) w := by
    unfold Term.plug; rw [rawJLimitSub,rawShiftSub,rawPrependCoverSub,termSubRen,termSubRen,termSubId,termSubId]; rfl
  rw [eq₃] at e₃
  exact (JRep.rawLimit _ _ _ (rawShiftRep ⟨u,.refl _,hvu⟩) (rawPrependCoverRep v cover hcr) hfr).prefix e₃

def prependAnswer (g : Nat) : JAnswer g J where
  kind := JG _ _
  leaf := (prependLeafHandler (g:=g)).term
  succ := (prependSuccHandler (g:=g)).term
  limit := (prependLimitHandler (g:=g)).term
  leafValue := .lam _ _
  succValue := .lam _ _
  limitValue := .lam _ _
  rep := fun d t=>JRep g (prependTree d) t
  closePrefix := fun e r=>r.prefix e
  leafLaw := prependLeafLaw
  succLaw := prependSuccLaw
  limitLaw := prependLimitLaw

/-- Actual normalized decorated-index transform preserves selected
extensional J representation for every coherently represented input tree. -/
theorem prependDecorationRep (tree : Tm g [] [] J) (d : Decorated) (h : JRep g d tree.term) :
    JRep g (prependTree d) (prependDecoration tree).term := h.fold (prependAnswer g)

#print axioms prependDecorationRep
end NativeLongAsk.IterativeCollapseTerms
