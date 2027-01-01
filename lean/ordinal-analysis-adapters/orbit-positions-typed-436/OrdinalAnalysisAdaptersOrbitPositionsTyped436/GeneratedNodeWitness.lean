import OrdinalAnalysisAdaptersOrbitPositionsTyped436.GeneratedDirectFields
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
namespace NativeLongAsk.IterativeCollapseTerms
open IterativeCollapseTypes OrderPotential OrderFormation OrderGradedTyping NativeLazyReceipt
open NativeQuery.NativeSelectedSemantics

/-- Actual lexical record source (not an abstract correctness assumption).
An occurrence lies in the image of the literal node constructor after
substituting its evaluated tag/child arguments. -/
inductive NodeWitness (g : Nat) : Term→Prop
  | intro {Δ : List Kind} {Γ : List Ty} (valid : Tm g Δ Γ ValidTy) (before : Tm g Δ Γ BeforeTy)
      (tag : Tm g Δ Γ CN) (root : Tm g Δ Γ J) (seed : Tm g Δ Γ L) (child : Tm g Δ Γ ChildTy)
      (σ : Nat→Term) (hv : Value (tag.term.sub σ)) :
      NodeWitness g (nodePayload valid before tag root seed child σ)

theorem NodeWitness.value {g : Nat} {m : Term} (h : NodeWitness g m) : Value m := by
  cases h with
  | intro v c a r s f σ hv => exact nodeRawValue v c a r s f σ

def NodeResult (g : Nat) (t : Term) : Prop := ∃ m,Silent t (rawUPack m) ∧ NodeWitness g m

theorem NodeResult.prefix {g : Nat} {t u : Term} (h : Silent t u) (r : NodeResult g u) : NodeResult g t := by
  obtain ⟨m,e,w⟩:=r
  exact ⟨m,silentTrans h e,w⟩

theorem NodeResult.packed {g : Nat} {t : Term} (r : NodeResult g t) : PackedEvaluation t := by
  obtain ⟨m,e,w⟩:=r
  exact ⟨m,w.value,e⟩

variable {g : Nat}
variable (valid : Tm g [] [] ValidTy) (before : Tm g [] [] BeforeTy)

theorem nodeTelescope {Δ : List Kind} {Γ : List Ty}
    (v : Tm g Δ Γ ValidTy) (c : Tm g Δ Γ BeforeTy)
    (tag : Tm g Δ Γ CN) (root : Tm g Δ Γ J) (seed : Tm g Δ Γ L) (child : Tm g Δ Γ ChildTy)
    (as : List Ty) (xs ys : List Term) (h : as.length=xs.length) (ev : EvalFields xs ys)
    (hv : Value (tag.term.sub (env ys.reverse))) :
    NodeResult g (apps (lams as (nodePackage v c tag root seed child).term) xs) := by
  refine NodeResult.prefix (telescopePending as xs ys _ h ev) ?_
  rw [nodePackageRaw,rawUPackSub]
  exact ⟨_,.refl _,.intro v c tag root seed child _ hv⟩

theorem generatedLeafNode (a : Nat) (k : Term) (hk : NumRep a k) : NodeResult g (.app (generatedLeafHandler valid before).term k) := by
  obtain ⟨v,e,hv⟩:=hk
  unfold generatedLeafHandler
  change NodeResult g (apps (lams [CN] _) [k])
  exact nodeTelescope _ _ _ _ _ _ _ _ _ rfl (.cons e hv.1 .nil) hv.1

theorem generatedSuccNode (a : Nat) (k r : Term) (hk : NumRep a k) (hr : NodeResult g r) :
    NodeResult g (.app (.app (generatedSuccHandler valid before).term k) r) := by
  obtain ⟨v,e,hv⟩:=hk
  obtain ⟨m,em,hm⟩:=hr
  unfold generatedSuccHandler
  change NodeResult g (apps (lams [CN,U] _) [k,r])
  exact nodeTelescope _ _ _ _ _ _ _ _ _ rfl (.cons e hv.1 (.cons em (rawUPackValue m) .nil)) hv.1

theorem generatedLimitNode (a : Nat) (cover : Nat→Nat) (k c f : Term)
    (hk : NumRep a k) (hc : ∀ n u,NumRep n u→NumRep (cover n) (.app c u))
    (hf : ∀ n u,NumRep n u→NodeResult g (.app f u)) :
    NodeResult g (.app (.app (.app (generatedLimitHandler valid before).term k) c) f) := by
  obtain ⟨v,e,hv⟩:=hk
  obtain ⟨cv,ce,hcv,cr⟩:=maskRepValue hc
  obtain ⟨fv,fe,hfv⟩:=PackedEvaluation.argValue (hf 0 (numeral 0) (canonicalNumRep 0)).packed
  unfold generatedLimitHandler
  change NodeResult g (apps (lams [CN,.arr CN CN,.arr CN U] _) [k,c,f])
  exact nodeTelescope _ _ _ _ _ _ _ _ _ rfl (.cons e hv.1 (.cons ce hcv (.cons fe hfv .nil))) hv.1

def generatedNodeAnswer : JAnswer g U where
  kind := UG _ _
  leaf := (generatedLeafHandler valid before).term
  succ := (generatedSuccHandler valid before).term
  limit := (generatedLimitHandler valid before).term
  leafValue := .lam _ _
  succValue := .lam _ _
  limitValue := .lam _ _
  rep _ := NodeResult g
  closePrefix := NodeResult.prefix
  leafLaw a k := generatedLeafNode valid before a k
  succLaw a _d k r := generatedSuccNode valid before a k r
  limitLaw a cover _children k c f := generatedLimitNode valid before a cover k c f

theorem generatedNode (tree : Tm g [] [] J) (d : Decorated) (r : JRep g d tree.term) :
    NodeResult g (generatedPackage tree valid before).term := by
  rw [generatedPackageHandlers]
  exact r.fold (generatedNodeAnswer valid before)

#print axioms generatedNode
end NativeLongAsk.IterativeCollapseTerms
