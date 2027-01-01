import OrdinalAnalysisAdaptersOrbitPositionsTyped436.GeneratedOccurrenceSucc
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
theorem limitCorePrefix {g a : Nat} {P : Nat→Nat} {R : Nat→Nat→Nat} {cover : Nat→Nat} {d : Nat→Decorated} {t u : Term} (h : Silent t u)
    (r : ∃ m child cs,Silent u (rawUPack m) ∧ NodeSeedOrigin g a P R m child (rawLNum (rawSeedChildren cs)) ∧ (∀ n k,NumRep n k→TreeOccurrence g P R (d n) (.app cs k)) ∧ ∀ n k,NumRep n k→TreeOccurrence g P R (d (cover n)) (.app child k)) :
    ∃ m child cs,Silent t (rawUPack m) ∧ NodeSeedOrigin g a P R m child (rawLNum (rawSeedChildren cs)) ∧ (∀ n k,NumRep n k→TreeOccurrence g P R (d n) (.app cs k)) ∧ ∀ n k,NumRep n k→TreeOccurrence g P R (d (cover n)) (.app child k) := by
  obtain ⟨m,c,cs,e,hr,rr,k⟩:=r; exact ⟨m,c,cs,silentTrans h e,hr,rr,k⟩

theorem generatedLimitOccurrence (a : Nat) (cover : Nat→Nat) (d : Nat→Decorated) (k c f : Term)
    (hk : NumRep a k) (hc : ∀ n u,NumRep n u→NumRep (cover n) (.app c u))
    (hf : ∀ n u,NumRep n u→TreeOccurrence g P R (d n) (.app f u)) :
    TreeOccurrence g P R (.limit a cover d) (.app (.app (.app (generatedLimitHandler valid before).term k) c) f) := by
  refine ⟨generatedLimitIndex valid before P R hp hr a cover d k c f hk hc (fun n u hu=>(hf n u hu).index),?_⟩
  obtain ⟨v,e,hv⟩:=hk
  obtain ⟨cv,ce,hcv,cr⟩:=maskRepValue hc
  obtain ⟨fv,fe,hfv⟩:=PackedEvaluation.argValue (hf 0 (numeral 0) (canonicalNumRep 0)).packed
  have fr : ∀ n u,NumRep n u→TreeOccurrence g P R (d n) (.app fv u) := by
    intro n u hu; exact TreeOccurrence.after (silentAppL fe u) (hf n u hu)
  unfold generatedLimitHandler
  change ∃ m child cs,Silent (apps (lams [CN,.arr CN CN,.arr CN U] _) [k,c,f]) (rawUPack m) ∧ NodeSeedOrigin g a P R m child (rawLNum (rawSeedChildren cs)) ∧ (∀ n k,NumRep n k→TreeOccurrence g P R (d n) (.app cs k)) ∧ ∀ n k,NumRep n k→TreeOccurrence g P R (d (cover n)) (.app child k)
  apply limitCorePrefix (telescopePending [CN,.arr CN CN,.arr CN U] [k,c,f] [v,cv,fv] _ rfl (.cons e hv.1 (.cons ce hcv (.cons fe hfv .nil))))
  rw [nodePackageRaw,rawUPackSub]
  refine ⟨_,rawCoverChild cv fv,fv,.refl _,?_,fr,?_⟩
  · let F := Ty.arr CN U
    let K := Ty.arr CN CN
    let ci : Tm g [] (CN::F::K::CN::[]) U := (Tm.var 1 rfl (.arr (cnGraded _ _) (UG _ _))).app (Tm.var 0 rfl (cnGraded _ _))
    let seed : Tm g [] (F::K::CN::[]) L := lNum (Tm.lam (cnGraded _ _) (childSeed ci (childTag ci)))
    have he : seed.term.sub (env [v,cv,fv].reverse)=rawLNum (rawSeedChildren fv) := by
      unfold seed
      rw [rawLNumTerm,rawLNumSub]
      change rawLNum ((rawSeedChildren (.var 0)).sub (env [v,cv,fv].reverse)) = _
      rw [rawSeedChildrenSub];rfl
    rw [←he]
    refine .intro _ _ _ _ seed _ _ hv.1 ⟨v,.refl _,hv⟩ ?_ ?_
    · rw [closedWeakenPrefixSub]; exact hp
    · rw [closedWeakenPrefixSub]; exact hr
  intro n u hu
  obtain ⟨w,we,wv⟩:=hu
  refine TreeOccurrence.prefix (silentTrans (silentAppR we (.lam _ _)) (rawCoverChildApply cv fv w wv.1)) ?_
  exact fr (cover n) (.app cv w) (cr n w ⟨w,.refl _,wv⟩)


end NativeLongAsk.IterativeCollapseTerms
