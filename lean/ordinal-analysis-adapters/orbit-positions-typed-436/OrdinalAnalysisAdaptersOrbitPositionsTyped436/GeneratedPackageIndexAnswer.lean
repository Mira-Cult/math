import OrdinalAnalysisAdaptersOrbitPositionsTyped436.GeneratedPackageIndexAnswerBase
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
namespace NativeLongAsk.IterativeCollapseTerms
open IterativeCollapseTypes OrderPotential OrderFormation OrderGradedTyping NativeLazyReceipt
open NativeQuery.NativeSelectedSemantics
open NativeLongAsk.ParametricPR.Typed (MaskRep CmpRep)

variable {g : Nat} (valid : Tm g [] [] ValidTy) (before : Tm g [] [] BeforeTy)
variable (P : Nat→Nat) (R : Nat→Nat→Nat) (hp : MaskRep P valid.term) (hr : CmpRep R before.term)

include hp hr

theorem generatedLimitIndex (a : Nat) (cover : Nat→Nat) (d : Nat→Decorated) (k c f : Term)
    (hk : NumRep a k) (hc : ∀ n u,NumRep n u→NumRep (cover n) (.app c u))
    (hf : ∀ n u,NumRep n u→IndexPackage g P R (d n) (.app f u)) :
    IndexPackage g P R (.limit a cover d) (.app (.app (.app (generatedLimitHandler valid before).term k) c) f) := by
  obtain ⟨v,e,hv⟩:=hk
  obtain ⟨cv,ce,hcv,cr⟩:=maskRepValue hc
  obtain ⟨fv,fe,hfv⟩:=PackedEvaluation.argValue (hf 0 (numeral 0) (canonicalNumRep 0)).tagged.packed
  have fr : ∀ n u,NumRep n u→IndexPackage g P R (d n) (.app fv u) := by
    intro n u hu; exact IndexPackage.after (silentAppL fe u) (hf n u hu)
  unfold generatedLimitHandler
  change IndexPackage g P R (.limit a cover d) (apps (lams [CN,.arr CN CN,.arr CN U] _) [k,c,f])
  refine indexTelescope _ _ _ _ _ _ _ _ _ rfl (.cons e hv.1 (.cons ce hcv (.cons fe hfv .nil))) P R (.limit a cover d) ⟨v,.refl _,hv⟩ hv.1 ?_ ?_ ?_ ?_
  · rw [closedWeakenPrefixSub]; exact hp
  · rw [closedWeakenPrefixSub]; exact hr
  · intro hvalid
    rw [rawJLimitTerm,rawJLimitSub]
    change JRep g (.limit a cover d) (rawJLimit v cv ((rawRootChildren (.var 0)).sub (env [v,cv,fv].reverse)))
    rw [rawRootChildrenSub]
    change JRep g (.limit a cover d) (rawJLimit v cv (rawRootChildren fv))
    exact JRep.rawLimit _ _ _ ⟨v,.refl _,hv⟩ cr (rawRootChildrenRep d fv hvalid.2 fr)
  · intro hvalid b q h hn u hu
    cases h with
    | root=>exact False.elim (hn rfl)
    | limit hc hn' h=>
      change JRep g q (rawChildIndex (.app ((rawCoverChild (.var 1) (.var 0)).sub (env [v,cv,fv].reverse)) u) u)
      rw [rawCoverChildSub]
      change JRep g q (rawChildIndex (.app (rawCoverChild cv fv) u) u)
      exact (rawCoverChildRep d cover cv fv cr fr b u hu).read (hvalid.2 _) _ _ h u hu

def generatedIndexAnswer : JAnswer g U where
  kind := UG _ _
  leaf := (generatedLeafHandler valid before).term
  succ := (generatedSuccHandler valid before).term
  limit := (generatedLimitHandler valid before).term
  leafValue := .lam _ _
  succValue := .lam _ _
  limitValue := .lam _ _
  rep d := IndexPackage g P R d
  closePrefix := IndexPackage.prefix
  leafLaw a k := generatedLeafIndex valid before P R hp hr a k
  succLaw a d k r := generatedSuccIndex valid before P R hp hr a d k r
  limitLaw a cover children k c f := generatedLimitIndex valid before P R hp hr a cover children k c f

theorem generatedPackageIndex (tree : Tm g [] [] J) (d : Decorated) (r : JRep g d tree.term) :
    IndexPackage g P R d (generatedPackage tree valid before).term := by
  rw [generatedPackageHandlers]
  exact r.fold (generatedIndexAnswer valid before P R hp hr)

#print axioms generatedPackageIndex
end NativeLongAsk.IterativeCollapseTerms
