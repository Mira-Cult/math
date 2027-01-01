import OrdinalAnalysisAdaptersOrbitPositionsTyped436.GeneratedPackageTag
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
namespace NativeLongAsk.IterativeCollapseTerms
open IterativeCollapseTypes OrderPotential OrderFormation OrderGradedTyping NativeLazyReceipt
open NativeQuery.NativeSelectedSemantics
variable {g : Nat}
variable (valid : Tm g [] [] ValidTy) (before : Tm g [] [] BeforeTy)

theorem taggedTelescope {Δ : List Kind} {Γ : List Ty}
    (valid : Tm g Δ Γ ValidTy) (before : Tm g Δ Γ BeforeTy)
    (tag : Tm g Δ Γ CN) (root : Tm g Δ Γ J) (seed : Tm g Δ Γ L) (child : Tm g Δ Γ ChildTy)
    (as : List Ty) (xs ys : List Term) (h : as.length=xs.length) (ev : EvalFields xs ys)
    (a : Nat) (ht : NumRep a (tag.term.sub (env ys.reverse))) (hv : Value (tag.term.sub (env ys.reverse))) :
    TaggedPackage a (apps (lams as (nodePackage valid before tag root seed child).term) xs) :=
  TaggedPackage.prefix (telescopePending as xs ys _ h ev) (nodePackageTaggedSub valid before tag root seed child _ a ht hv)

theorem generatedLeafTagged (a : Nat) (k : Term) (hk : NumRep a k) : TaggedPackage a (.app (generatedLeafHandler valid before).term k) := by
  obtain ⟨v,e,hv⟩:=hk
  unfold generatedLeafHandler
  change TaggedPackage a (apps (lams [CN] _) [k])
  exact taggedTelescope _ _ _ _ _ _ _ _ _ rfl (.cons e hv.1 .nil) a ⟨v,.refl _,hv⟩ hv.1

theorem generatedSuccTagged (a b : Nat) (k r : Term) (hk : NumRep a k) (hr : TaggedPackage b r) :
    TaggedPackage a (.app (.app (generatedSuccHandler valid before).term k) r) := by
  obtain ⟨v,e,hv⟩:=hk
  obtain ⟨m,hm,em,_⟩:=hr
  unfold generatedSuccHandler
  change TaggedPackage a (apps (lams [CN,U] _) [k,r])
  exact taggedTelescope _ _ _ _ _ _ _ _ _ rfl (.cons e hv.1 (.cons em (rawUPackValue m) .nil)) a ⟨v,.refl _,hv⟩ hv.1

theorem generatedLimitTagged (a : Nat) (cover labels : Nat→Nat) (k c f : Term)
    (hk : NumRep a k) (hc : ∀ n u,NumRep n u→NumRep (cover n) (.app c u))
    (hf : ∀ n u,NumRep n u→TaggedPackage (labels n) (.app f u)) :
    TaggedPackage a (.app (.app (.app (generatedLimitHandler valid before).term k) c) f) := by
  obtain ⟨v,e,hv⟩:=hk
  obtain ⟨cv,ce,hcv,cr⟩:=maskRepValue hc
  obtain ⟨fv,fe,hfv⟩:=PackedEvaluation.argValue (hf 0 (numeral 0) (canonicalNumRep 0)).packed
  unfold generatedLimitHandler
  change TaggedPackage a (apps (lams [CN,.arr CN CN,.arr CN U] _) [k,c,f])
  exact taggedTelescope _ _ _ _ _ _ _ _ _ rfl (.cons e hv.1 (.cons ce hcv (.cons fe hfv .nil))) a ⟨v,.refl _,hv⟩ hv.1

def generatedTagAnswer : JAnswer g U where
  kind := UG _ _
  leaf := (generatedLeafHandler valid before).term
  succ := (generatedSuccHandler valid before).term
  limit := (generatedLimitHandler valid before).term
  leafValue := .lam _ _
  succValue := .lam _ _
  limitValue := .lam _ _
  rep d := TaggedPackage d.tag
  closePrefix := TaggedPackage.prefix
  leafLaw a k := generatedLeafTagged valid before a k
  succLaw a d k r := generatedSuccTagged valid before a d.tag k r
  limitLaw a cover children k c f := generatedLimitTagged valid before a cover (fun n=>(children n).tag) k c f

/-- The actual generated package fold returns a concrete lexical record
whose selected tag projection is exactly the source decorated root. -/
theorem generatedPackageTag (tree : Tm g [] [] J) (d : Decorated) (r : JRep g d tree.term) :
    TaggedPackage d.tag (generatedPackage tree valid before).term := by
  rw [generatedPackageHandlers]
  exact r.fold (generatedTagAnswer valid before)

#print axioms generatedPackageTag
end NativeLongAsk.IterativeCollapseTerms
