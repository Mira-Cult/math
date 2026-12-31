import OrdinalAnalysisAdaptersOrbitPositionsTyped436.GeneratedNodeWitness
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.GeneratedPackageIndexChildren
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
namespace NativeLongAsk.IterativeCollapseTerms
open IterativeCollapseTypes OrderPotential OrderFormation OrderGradedTyping NativeLazyReceipt
open NativeQuery.NativeSelectedSemantics
open NativeLongAsk.ParametricPR.Typed (MaskRep CmpRep)

/-- The exact generating node and its literal child function. The
numerical representative is part of a selected occurrence, so that the
chosen child package can retain its actual (possibly noncanonical)
syntax, not merely a matching ordinal label. -/
inductive NodeOrigin (g a : Nat) (P : Nat→Nat) (R : Nat→Nat→Nat) : Term→Term→Prop
  | intro {Δ : List Kind} {Γ : List Ty} (valid : Tm g Δ Γ ValidTy) (before : Tm g Δ Γ BeforeTy)
      (tag : Tm g Δ Γ CN) (root : Tm g Δ Γ J) (seed : Tm g Δ Γ L) (child : Tm g Δ Γ ChildTy)
      (σ : Nat→Term) (hv : Value (tag.term.sub σ)) (ht : NumRep a (tag.term.sub σ))
      (hp : MaskRep P (valid.term.sub σ)) (hr : CmpRep R (before.term.sub σ)) :
      NodeOrigin g a P R (nodePayload valid before tag root seed child σ) (child.term.sub σ)

theorem NodeOrigin.witness {g a : Nat} {P : Nat→Nat} {R : Nat→Nat→Nat} {m child : Term} (h : NodeOrigin g a P R m child) : NodeWitness g m := by
  cases h with
  | intro v c t r s f σ hv ht hp hr=>exact .intro v c t r s f σ hv

/-- Structural occurrence certificate. At a successor the same child
is selected, at a limit the actual cover callback is used. Every
observational numeral is allowed in the child function. -/
def TreeOccurrence (g : Nat) (P : Nat→Nat) (R : Nat→Nat→Nat) : Decorated→Term→Prop := Decorated.rec (motive:=fun _=>Term→Prop)
  (fun a t=>∃ m child,Silent t (rawUPack m) ∧ NodeOrigin g a P R m child)
  (fun a _ rec t=>∃ m child,Silent t (rawUPack m) ∧ NodeOrigin g a P R m child ∧
    ∀ n k,NumRep n k→ rec (.app child k))
  (fun a cover _ rec t=>∃ m child,Silent t (rawUPack m) ∧ NodeOrigin g a P R m child ∧
    ∀ n k,NumRep n k→ rec (cover n) (.app child k))

theorem TreeOccurrence.prefix {g : Nat} {P : Nat→Nat} {R : Nat→Nat→Nat} {d : Decorated} {t u : Term} (h : Silent t u) (r : TreeOccurrence g P R d u) : TreeOccurrence g P R d t := by
  cases d with
  | leaf a=>obtain ⟨m,c,e,hr⟩:=r; exact ⟨m,c,silentTrans h e,hr⟩
  | succ a d=>obtain ⟨m,c,e,hr,k⟩:=r; exact ⟨m,c,silentTrans h e,hr,k⟩
  | limit a cover ds=>obtain ⟨m,c,e,hr,k⟩:=r; exact ⟨m,c,silentTrans h e,hr,k⟩

theorem TreeOccurrence.after {g : Nat} {P : Nat→Nat} {R : Nat→Nat→Nat} {d : Decorated} {t u : Term} (h : Silent t u) (r : TreeOccurrence g P R d t) : TreeOccurrence g P R d u := by
  cases d with
  | leaf a=>obtain ⟨m,c,e,hr⟩:=r; exact ⟨m,c,silentCancel h e (rawUPackValue m),hr⟩
  | succ a d=>obtain ⟨m,c,e,hr,k⟩:=r; exact ⟨m,c,silentCancel h e (rawUPackValue m),hr,k⟩
  | limit a cover ds=>obtain ⟨m,c,e,hr,k⟩:=r; exact ⟨m,c,silentCancel h e (rawUPackValue m),hr,k⟩

theorem TreeOccurrence.normal {g : Nat} {P : Nat→Nat} {R : Nat→Nat→Nat} {d : Decorated} {t : Term} (r : TreeOccurrence g P R d t) :
    ∃ m,Silent t (rawUPack m) ∧ TreeOccurrence g P R d (rawUPack m) ∧ NodeWitness g m := by
  cases d with
  | leaf a=>obtain ⟨m,c,e,hr⟩:=r; exact ⟨m,e,⟨m,c,.refl _,hr⟩,hr.witness⟩
  | succ a d=>obtain ⟨m,c,e,hr,k⟩:=r; exact ⟨m,e,⟨m,c,.refl _,hr,k⟩,hr.witness⟩
  | limit a cover ds=>obtain ⟨m,c,e,hr,k⟩:=r; exact ⟨m,e,⟨m,c,.refl _,hr,k⟩,hr.witness⟩

theorem TreeOccurrence.packed {g : Nat} {P : Nat→Nat} {R : Nat→Nat→Nat} {d : Decorated} {t : Term} (r : TreeOccurrence g P R d t) : PackedEvaluation t := by
  obtain ⟨m,e,hr,w⟩:=r.normal
  exact ⟨m,w.value,e⟩

/-- Common projection of a tree occurrence: every node retains its
actual constructor and child function, independently of whether the
current node has any smaller coordinate. -/
theorem TreeOccurrence.origin {g : Nat} {P : Nat→Nat} {R : Nat→Nat→Nat} {d : Decorated} {t : Term} (r : TreeOccurrence g P R d t) :
    ∃ m child,Silent t (rawUPack m) ∧ NodeOrigin g d.tag P R m child := by
  cases d with
  | leaf a=>exact r
  | succ a d=>obtain ⟨m,c,e,h,k⟩:=r; exact ⟨m,c,e,h⟩
  | limit a cover ds=>obtain ⟨m,c,e,h,k⟩:=r; exact ⟨m,c,e,h⟩

variable {g : Nat} (valid : Tm g [] [] ValidTy) (before : Tm g [] [] BeforeTy)
variable (P : Nat→Nat) (R : Nat→Nat→Nat) (hp : MaskRep P valid.term) (hr : CmpRep R before.term)
include hp hr

theorem generatedLeafOccurrence (a : Nat) (k : Term) (hk : NumRep a k) : TreeOccurrence g P R (.leaf a) (.app (generatedLeafHandler valid before).term k) := by
  obtain ⟨v,e,hv⟩:=hk
  unfold generatedLeafHandler
  apply TreeOccurrence.prefix (silentAppR e (.lam _ _))
  apply TreeOccurrence.prefix (silentBeta CN _ hv.1)
  unfold Term.plug
  rw [nodePackageRaw,rawUPackSub]
  refine ⟨_,_,.refl _,.intro (valid.weak CN) (before.weak CN) (Tm.var 0 rfl (cnGraded _ _)) _ _ _ _ hv.1 ⟨v,.refl _,hv⟩ ?_ ?_⟩
  · simpa only [Tm.weak,Tm.rename,termSubRen,closedTmSub] using hp
  · simpa only [Tm.weak,Tm.rename,termSubRen,closedTmSub] using hr

theorem generatedSuccOccurrence (a : Nat) (d : Decorated) (k r : Term) (hk : NumRep a k) (rr : TreeOccurrence g P R d r) :
    TreeOccurrence g P R (.succ a d) (.app (.app (generatedSuccHandler valid before).term k) r) := by
  obtain ⟨v,e,hv⟩:=hk
  obtain ⟨m,me,mr,mw⟩:=rr.normal
  unfold generatedSuccHandler
  change TreeOccurrence g P R (.succ a d) (apps (lams [CN,U] _) [k,r])
  apply TreeOccurrence.prefix (telescopePending [CN,U] [k,r] [v,rawUPack m] _ rfl (.cons e hv.1 (.cons me (rawUPackValue m) .nil)))
  rw [nodePackageRaw,rawUPackSub]
  refine ⟨_,_,.refl _,.intro _ _ _ _ _ _ _ hv.1 ⟨v,.refl _,hv⟩ ?_ ?_,?_⟩
  · rw [closedWeakenPrefixSub]; exact hp
  · rw [closedWeakenPrefixSub]; exact hr
  intro n u hu
  obtain ⟨w,we,wv⟩:=hu
  change TreeOccurrence g P R d (.app (.lam CN ((rawUPack m).ren (·+1))) u)
  apply TreeOccurrence.prefix (silentAppR we (.lam _ _))
  have he:=silentBeta CN ((rawUPack m).ren (·+1)) wv.1
  rw [plugLift] at he
  exact TreeOccurrence.prefix he mr

theorem generatedLimitOccurrence (a : Nat) (cover : Nat→Nat) (d : Nat→Decorated) (k c f : Term)
    (hk : NumRep a k) (hc : ∀ n u,NumRep n u→NumRep (cover n) (.app c u))
    (hf : ∀ n u,NumRep n u→TreeOccurrence g P R (d n) (.app f u)) :
    TreeOccurrence g P R (.limit a cover d) (.app (.app (.app (generatedLimitHandler valid before).term k) c) f) := by
  obtain ⟨v,e,hv⟩:=hk
  obtain ⟨cv,ce,hcv,cr⟩:=maskRepValue hc
  obtain ⟨fv,fe,hfv⟩:=PackedEvaluation.argValue (hf 0 (numeral 0) (canonicalNumRep 0)).packed
  have fr : ∀ n u,NumRep n u→TreeOccurrence g P R (d n) (.app fv u) := by
    intro n u hu; exact TreeOccurrence.after (silentAppL fe u) (hf n u hu)
  unfold generatedLimitHandler
  change TreeOccurrence g P R (.limit a cover d) (apps (lams [CN,.arr CN CN,.arr CN U] _) [k,c,f])
  apply TreeOccurrence.prefix (telescopePending [CN,.arr CN CN,.arr CN U] [k,c,f] [v,cv,fv] _ rfl (.cons e hv.1 (.cons ce hcv (.cons fe hfv .nil))))
  rw [nodePackageRaw,rawUPackSub]
  refine ⟨_,_,.refl _,.intro _ _ _ _ _ _ _ hv.1 ⟨v,.refl _,hv⟩ ?_ ?_,?_⟩
  · rw [closedWeakenPrefixSub]; exact hp
  · rw [closedWeakenPrefixSub]; exact hr
  intro n u hu
  change TreeOccurrence g P R (d (cover n)) (.app ((rawCoverChild (.var 1) (.var 0)).sub (env [v,cv,fv].reverse)) u)
  rw [rawCoverChildSub]
  obtain ⟨w,we,wv⟩:=hu
  refine TreeOccurrence.prefix (silentTrans (silentAppR we (.lam _ _)) (rawCoverChildApply cv fv w wv.1)) ?_
  exact fr (cover n) (.app cv w) (cr n w ⟨w,.refl _,wv⟩)

def generatedOccurrenceAnswer : JAnswer g U where
  kind := UG _ _
  leaf := generatedLeafHandler valid before
  succ := generatedSuccHandler valid before
  limit := generatedLimitHandler valid before
  leafValue := .lam _ _
  succValue := .lam _ _
  limitValue := .lam _ _
  rep := TreeOccurrence g P R
  closePrefix := TreeOccurrence.prefix
  leafLaw a k := generatedLeafOccurrence valid before P R hp hr a k
  succLaw a d k r := generatedSuccOccurrence valid before P R hp hr a d k r
  limitLaw a cover children k c f := generatedLimitOccurrence valid before P R hp hr a cover children k c f

theorem generatedOccurrence (tree : Tm g [] [] J) (d : Decorated) (r : JRep g d tree.term) :
    TreeOccurrence g P R d (generatedPackage tree valid before).term := by
  rw [generatedPackageHandlers]
  exact r.fold (generatedOccurrenceAnswer valid before P R hp hr)

#print axioms generatedOccurrence
end NativeLongAsk.IterativeCollapseTerms
