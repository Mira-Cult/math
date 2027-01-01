import OrdinalAnalysisAdaptersOrbitPositionsTyped436.GeneratedPackageContains
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.ClosedPureTerms
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
namespace NativeLongAsk.IterativeCollapseTerms
open IterativeCollapseTypes OrderPotential OrderFormation OrderGradedTyping NativeLazyReceipt
open NativeQuery.NativeSelectedSemantics
open NativeLongAsk.ParametricPR.Typed (MaskRep CmpRep)
variable {g : Nat} {Δ : List Kind} {Γ : List Ty}

def ContainsPackage (P : Nat→Nat) (R : Nat→Nat→Nat) (a : Nat) (t : Term) : Prop :=
  ∃ m,Value m ∧ Silent t (rawUPack m) ∧ NumRep a (rawProject (MFields PL L) CN 11 m) ∧
    MaskRep (containsValue P R a) (rawProject (MFields PL L) ValidTy 10 m)

theorem ContainsPackage.prefix {P : Nat→Nat} {R : Nat→Nat→Nat} {a : Nat} {t u : Term}
    (h : Silent t u) (r : ContainsPackage P R a u) : ContainsPackage P R a t := by
  obtain ⟨m,hm,e,hr,hc⟩:=r
  exact ⟨m,hm,silentTrans h e,hr,hc⟩

theorem ContainsPackage.tagged {P : Nat→Nat} {R : Nat→Nat→Nat} {a : Nat} {t : Term}
    (r : ContainsPackage P R a t) : TaggedPackage a t := by
  obtain ⟨m,hm,e,hr,_⟩:=r
  exact ⟨m,hm,e,hr⟩

theorem nodePackageContainsSub (valid : Tm g Δ Γ ValidTy) (before : Tm g Δ Γ BeforeTy)
    (tag : Tm g Δ Γ CN) (root : Tm g Δ Γ J) (seed : Tm g Δ Γ L) (child : Tm g Δ Γ ChildTy)
    (σ : Nat→Term) (P : Nat→Nat) (R : Nat→Nat→Nat) (a : Nat)
    (ht : NumRep a (tag.term.sub σ)) (hv : Value (tag.term.sub σ))
    (hp : MaskRep P (valid.term.sub σ)) (hr : CmpRep R (before.term.sub σ)) :
    ContainsPackage P R a ((nodePackage valid before tag root seed child).term.sub σ) := by
  rw [nodePackageRaw,rawUPackSub,nodeFieldsRaw,rawRecordSub]
  refine ⟨_,.gen _ _,.refl _,?_,?_⟩
  · apply numRepPrefix _ ht
    let xs := ((nodeFields valid before tag root seed child).values.terms).map (fun t=>t.sub σ)
    have rr := rawProjectEval (MFields PL L) CN 11 xs xs rfl (by decide)
      (nodeFieldsEvaluated valid before tag root seed child σ hv)
    exact rr
  · let xs := ((nodeFields valid before tag root seed child).values.terms).map (fun t=>t.sub σ)
    have rr := rawProjectEval (MFields PL L) ValidTy 10 xs xs rfl (by decide)
      (nodeFieldsEvaluated valid before tag root seed child σ hv)
    have rr' : Silent (rawProject (MFields PL L) ValidTy 10 (rawRecord (MFields PL L) xs))
      ((nodeFields valid before tag root seed child).contains.term.sub σ) := rr
    apply maskRepPrefix rr'
    rw [nodeContainsTerm,rawContainsFnSub]
    exact rawContainsFnRep _ _ _ P R a hp hr ht

variable (valid : Tm g [] [] ValidTy) (before : Tm g [] [] BeforeTy)
variable (P : Nat→Nat) (R : Nat→Nat→Nat) (hp : MaskRep P valid.term) (hr : CmpRep R before.term)

theorem containsTelescope {Δ : List Kind} {Γ : List Ty}
    (v : Tm g Δ Γ ValidTy) (c : Tm g Δ Γ BeforeTy)
    (tag : Tm g Δ Γ CN) (root : Tm g Δ Γ J) (seed : Tm g Δ Γ L) (child : Tm g Δ Γ ChildTy)
    (as : List Ty) (xs ys : List Term) (h : as.length=xs.length) (ev : EvalFields xs ys)
    (P : Nat→Nat) (R : Nat→Nat→Nat) (a : Nat) (ht : NumRep a (tag.term.sub (env ys.reverse)))
    (hv : Value (tag.term.sub (env ys.reverse))) (hp : MaskRep P (v.term.sub (env ys.reverse)))
    (hr : CmpRep R (c.term.sub (env ys.reverse))) :
    ContainsPackage P R a (apps (lams as (nodePackage v c tag root seed child).term) xs) :=
  ContainsPackage.prefix (telescopePending as xs ys _ h ev) (nodePackageContainsSub v c tag root seed child _ P R a ht hv hp hr)

theorem closedWeakenPrefixSub {A : Ty} (t : Tm g [] [] A) (pre : List Ty) (σ : Nat→Term) :
    (weakenPrefix t pre).term.sub σ=t.term := by
  induction pre generalizing σ with
  | nil=>exact closedTmSub t σ
  | cons a pre ih=>
    simp only [weakenPrefix,Tm.weak,Tm.rename,termSubRen]
    exact ih _

include hp hr
theorem generatedLeafContains (a : Nat) (k : Term) (hk : NumRep a k) :
    ContainsPackage P R a (.app (generatedLeafHandler valid before).term k) := by
  obtain ⟨v,e,hv⟩:=hk
  unfold generatedLeafHandler
  change ContainsPackage P R a (apps (lams [CN] _) [k])
  refine containsTelescope _ _ _ _ _ _ _ _ _ rfl (.cons e hv.1 .nil) P R a ⟨v,.refl _,hv⟩ hv.1 ?_ ?_
  · simpa only [Tm.weak,Tm.rename,termSubRen,closedTmSub] using hp
  · simpa only [Tm.weak,Tm.rename,termSubRen,closedTmSub] using hr

theorem generatedSuccContains (a b : Nat) (k r : Term) (hk : NumRep a k) (hchild : ContainsPackage P R b r) :
    ContainsPackage P R a (.app (.app (generatedSuccHandler valid before).term k) r) := by
  obtain ⟨v,e,hv⟩:=hk
  obtain ⟨m,hm,em,_,_⟩:=hchild
  unfold generatedSuccHandler
  change ContainsPackage P R a (apps (lams [CN,U] _) [k,r])
  refine containsTelescope _ _ _ _ _ _ _ _ _ rfl (.cons e hv.1 (.cons em (rawUPackValue m) .nil)) P R a ⟨v,.refl _,hv⟩ hv.1 ?_ ?_
  · rw [closedWeakenPrefixSub]; exact hp
  · rw [closedWeakenPrefixSub]; exact hr

theorem generatedLimitContains (a : Nat) (cover labels : Nat→Nat) (k c f : Term)
    (hk : NumRep a k) (hc : ∀ n u,NumRep n u→NumRep (cover n) (.app c u))
    (hf : ∀ n u,NumRep n u→ContainsPackage P R (labels n) (.app f u)) :
    ContainsPackage P R a (.app (.app (.app (generatedLimitHandler valid before).term k) c) f) := by
  obtain ⟨v,e,hv⟩:=hk
  obtain ⟨cv,ce,hcv,cr⟩:=maskRepValue hc
  obtain ⟨fv,fe,hfv⟩:=PackedEvaluation.argValue (hf 0 (numeral 0) (canonicalNumRep 0)).tagged.packed
  unfold generatedLimitHandler
  change ContainsPackage P R a (apps (lams [CN,.arr CN CN,.arr CN U] _) [k,c,f])
  refine containsTelescope _ _ _ _ _ _ _ _ _ rfl (.cons e hv.1 (.cons ce hcv (.cons fe hfv .nil))) P R a ⟨v,.refl _,hv⟩ hv.1 ?_ ?_
  · rw [closedWeakenPrefixSub]; exact hp
  · rw [closedWeakenPrefixSub]; exact hr

def generatedContainsAnswer : JAnswer g U where
  kind := UG _ _
  leaf := (generatedLeafHandler valid before).term
  succ := (generatedSuccHandler valid before).term
  limit := (generatedLimitHandler valid before).term
  leafValue := .lam _ _
  succValue := .lam _ _
  limitValue := .lam _ _
  rep d := ContainsPackage P R d.tag
  closePrefix := ContainsPackage.prefix
  leafLaw a k := generatedLeafContains valid before P R hp hr a k
  succLaw a d k r := generatedSuccContains valid before P R hp hr a d.tag k r
  limitLaw a cover children k c f := generatedLimitContains valid before P R hp hr a cover (fun n=>(children n).tag) k c f

/-- Actual root and containment fields of the whole generated package.
The returned containment mask is the original input mask/comparator
restricted to the decorated root, without a host-side test substituted. -/
theorem generatedPackageContains (tree : Tm g [] [] J) (d : Decorated) (r : JRep g d tree.term) :
    ContainsPackage P R d.tag (generatedPackage tree valid before).term := by
  rw [generatedPackageHandlers]
  exact r.fold (generatedContainsAnswer valid before P R hp hr)

#print axioms generatedPackageContains
end NativeLongAsk.IterativeCollapseTerms
