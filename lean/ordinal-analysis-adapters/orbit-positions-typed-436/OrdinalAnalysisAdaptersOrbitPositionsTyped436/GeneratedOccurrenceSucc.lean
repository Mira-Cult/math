import OrdinalAnalysisAdaptersOrbitPositionsTyped436.GeneratedOccurrenceLeaf
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
namespace NativeLongAsk.IterativeCollapseTerms
open IterativeCollapseTypes OrderPotential OrderFormation OrderGradedTyping NativeLazyReceipt
open NativeQuery.NativeSelectedSemantics
open NativeLongAsk.ParametricPR.Typed (MaskRep CmpRep)

variable {g : Nat} (valid : Tm g [] [] ValidTy) (before : Tm g [] [] BeforeTy)
variable (P : Nat→Nat) (R : Nat→Nat→Nat) (hp : MaskRep P valid.term) (hr : CmpRep R before.term)
include hp hr

omit hp hr in
theorem succCorePrefix {g a : Nat} {P : Nat→Nat} {R : Nat→Nat→Nat} {d : Decorated} {t u : Term} (h : Silent t u)
    (r : ∃ m child cs,Silent u (rawUPack m) ∧ NodeSeedOrigin g a P R m child (rawChildHighIdentity cs) ∧ TreeOccurrence g P R d cs ∧ ∀ n k,NumRep n k→TreeOccurrence g P R d (.app child k)) :
    ∃ m child u,Silent t (rawUPack m) ∧ NodeSeedOrigin g a P R m child (rawChildHighIdentity u) ∧ TreeOccurrence g P R d u ∧ ∀ n k,NumRep n k→TreeOccurrence g P R d (.app child k) := by
  obtain ⟨m,c,u,e,hr,rr,k⟩:=r; exact ⟨m,c,u,silentTrans h e,hr,rr,k⟩

theorem generatedSuccOccurrence (a : Nat) (d : Decorated) (k r : Term) (hk : NumRep a k) (rr : TreeOccurrence g P R d r) :
    TreeOccurrence g P R (.succ a d) (.app (.app (generatedSuccHandler valid before).term k) r) := by
  refine ⟨generatedSuccIndex valid before P R hp hr a d k r hk rr.index,?_⟩
  obtain ⟨v,e,hv⟩:=hk
  obtain ⟨m,me,mr,mw⟩:=rr.normal
  unfold generatedSuccHandler
  change ∃ m child u,Silent (apps (lams [CN,U] _) [k,r]) (rawUPack m) ∧ NodeSeedOrigin g a P R m child (rawChildHighIdentity u) ∧ TreeOccurrence g P R d u ∧ ∀ n k,NumRep n k→TreeOccurrence g P R d (.app child k)
  apply succCorePrefix (telescopePending [CN,U] [k,r] [v,rawUPack m] _ rfl (.cons e hv.1 (.cons me (rawUPackValue m) .nil)))
  rw [nodePackageRaw,rawUPackSub]
  refine ⟨_,.lam CN ((rawUPack m).ren (·+1)),rawUPack m,.refl _,?_,mr,?_⟩
  · have he : ((childHighIdentity (Tm.var 0 rfl (UG g []) : Tm g [] (U::CN::[]) U)).term.sub (env [v,rawUPack m].reverse)) = rawChildHighIdentity (rawUPack m) := by
      rw [rawChildHighIdentityTerm,rawChildHighIdentitySub];rfl
    rw [←he]
    refine .intro _ _ _ _ _ _ _ hv.1 ⟨v,.refl _,hv⟩ ?_ ?_
    · rw [closedWeakenPrefixSub]; exact hp
    · rw [closedWeakenPrefixSub]; exact hr
  intro n u hu
  obtain ⟨w,we,wv⟩:=hu
  change TreeOccurrence g P R d (.app (.lam CN ((rawUPack m).ren (·+1))) u)
  apply TreeOccurrence.prefix (silentAppR we (.lam _ _))
  have he:=silentBeta CN ((rawUPack m).ren (·+1)) wv.1
  rw [plugLift] at he
  exact TreeOccurrence.prefix he mr


end NativeLongAsk.IterativeCollapseTerms
