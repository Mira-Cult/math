import OrdinalAnalysisAdaptersOrbitPositionsTyped436.GeneratedPackageHandlers
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
namespace NativeLongAsk.IterativeCollapseTerms
open IterativeCollapseTypes OrderPotential OrderFormation OrderGradedTyping NativeLazyReceipt
open NativeQuery.NativeSelectedSemantics

/-- The actual generated lexical package has concrete hidden types and
an evaluated 12-field record. This theorem concerns packing only; its
fieldwise semantics is a separate invariant. -/
def PackedEvaluation (t : Term) : Prop := ∃ m,Value m ∧ Silent t (rawUPack m)

theorem PackedEvaluation.prefix {t u : Term} (h : Silent t u) (r : PackedEvaluation u) : PackedEvaluation t := by
  obtain ⟨m,hm,e⟩:=r
  exact ⟨m,hm,silentTrans h e⟩

theorem PackedEvaluation.argValue {t : Term} (h : PackedEvaluation (.app t (numeral 0))) : ∃ v,Silent t v ∧ Value v := by
  obtain ⟨m,hm,e⟩:=h
  obtain ⟨A,b,v,he,hx,hv,ht⟩:=silentAppToValue e (rawUPackValue m) _ _ rfl
  exact ⟨_,he,.lam _ _⟩

variable {g : Nat}
variable (valid : Tm g [] [] ValidTy) (before : Tm g [] [] BeforeTy)

theorem generatedLeafPacked (a : Nat) (k : Term) (hk : NumRep a k) : PackedEvaluation (.app (generatedLeafHandler valid before).term k) := by
  obtain ⟨v,e,hv⟩:=hk
  apply PackedEvaluation.prefix (silentAppR e (.lam _ _))
  apply PackedEvaluation.prefix (silentBeta CN _ hv.1)
  obtain ⟨m,hm,he⟩:=nodePackageSub (valid.weak CN) (before.weak CN) (Tm.var 0 rfl (cnGraded _ _))
    (jLeaf (Tm.var 0 rfl (cnGraded _ _))) (lSucc lZero) dummyChild (pop v)
  exact ⟨m,hm,he ▸ .refl _⟩

theorem packedTelescope {Δ : List Kind} {Γ : List Ty}
    (valid : Tm g Δ Γ ValidTy) (before : Tm g Δ Γ BeforeTy)
    (tag : Tm g Δ Γ CN) (root : Tm g Δ Γ J) (seed : Tm g Δ Γ L) (child : Tm g Δ Γ ChildTy)
    (as : List Ty) (xs ys : List Term) (h : as.length=xs.length) (ev : EvalFields xs ys) :
    PackedEvaluation (apps (lams as (nodePackage valid before tag root seed child).term) xs) := by
  obtain ⟨m,hm,he⟩:=nodePackageSub valid before tag root seed child (env ys.reverse)
  refine ⟨m,hm,?_⟩
  rw [←he]
  exact telescopePending as xs ys _ h ev

theorem generatedSuccPacked (a : Nat) (k r : Term) (hk : NumRep a k) (hr : PackedEvaluation r) :
    PackedEvaluation (.app (.app (generatedSuccHandler valid before).term k) r) := by
  obtain ⟨v,e,hv⟩:=hk
  obtain ⟨m,hm,em⟩:=hr
  unfold generatedSuccHandler
  change PackedEvaluation (apps (lams [CN,U] _) [k,r])
  exact packedTelescope _ _ _ _ _ _ _ _ _ rfl (.cons e hv.1 (.cons em (rawUPackValue m) .nil))

theorem generatedLimitPacked (a : Nat) (cover : Nat→Nat) (k c f : Term)
    (hk : NumRep a k) (hc : ∀ n u,NumRep n u→NumRep (cover n) (.app c u))
    (hf : ∀ n u,NumRep n u→PackedEvaluation (.app f u)) :
    PackedEvaluation (.app (.app (.app (generatedLimitHandler valid before).term k) c) f) := by
  obtain ⟨v,e,hv⟩:=hk
  obtain ⟨cv,ce,hcv,cr⟩:=maskRepValue hc
  obtain ⟨fv,fe,hfv⟩:=PackedEvaluation.argValue (hf 0 (numeral 0) (canonicalNumRep 0))
  unfold generatedLimitHandler
  change PackedEvaluation (apps (lams [CN,.arr CN CN,.arr CN U] _) [k,c,f])
  exact packedTelescope _ _ _ _ _ _ _ _ _ rfl (.cons e hv.1 (.cons ce hcv (.cons fe hfv .nil)))

def generatedPackingAnswer : JAnswer g U where
  kind := UG _ _
  leaf := (generatedLeafHandler valid before).term
  succ := (generatedSuccHandler valid before).term
  limit := (generatedLimitHandler valid before).term
  leafValue := .lam _ _
  succValue := .lam _ _
  limitValue := .lam _ _
  rep _ := PackedEvaluation
  closePrefix := PackedEvaluation.prefix
  leafLaw a k := generatedLeafPacked valid before a k
  succLaw a _d k r := generatedSuccPacked valid before a k r
  limitLaw a cover _children k c f := generatedLimitPacked valid before a cover k c f

theorem generatedPackagePacked (tree : Tm g [] [] J) (d : Decorated) (r : JRep g d tree.term) :
    PackedEvaluation (generatedPackage tree valid before).term := by
  rw [generatedPackageHandlers]
  exact r.fold (generatedPackingAnswer valid before)

#print axioms generatedPackagePacked
end NativeLongAsk.IterativeCollapseTerms
