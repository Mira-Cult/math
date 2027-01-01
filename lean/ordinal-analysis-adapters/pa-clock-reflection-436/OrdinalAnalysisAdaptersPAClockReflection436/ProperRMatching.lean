import OrdinalAnalysisAdaptersPAClockReflection436.ProperRLocalPass
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 7000000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.Signed.Preproof
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed
open scoped Aperture.PRA.Packed
variable {M:Type}[Ops M][Model M]
attribute [local instance] Classical.propDecidable
theorem cutResourcePos (a:M):cutResourceIndex (rawPos a)=Z := by
  unfold cutResourceIndex rawPos
  rw [fstPair,ite_eq_right (by intro h;rcases h with h|h;exact numeralNe 0 2 (by decide) h;exact numeralNe 0 3 (by decide) h)]
theorem cutResourceNeg (a:M):cutResourceIndex (rawNeg a)=Z := by
  unfold cutResourceIndex rawNeg
  rw [fstPair,ite_eq_right (by intro h;rcases h with h|h;exact numeralNe 1 2 (by decide) h;exact numeralNe 1 3 (by decide) h)]

structure UnaryMatch (A r:M):Prop where
  matching : branchOf (flipM A) (at2 rInversionIndexPR A r)=flipM (rbranch r)
  notUniv : viewTag (flipM A) (at2 rInversionIndexPR A r)≠lit 3
  lower : lowerPair A (rbranch r)
  inv : viewTag (flipM A) (at2 rInversionIndexPR A r)=O∨
    viewTag (flipM A) (at2 rInversionIndexPR A r)=lit 3∨
    viewTag (flipM A) (at2 rInversionIndexPR A r)=lit 5
  resourceZero:cutResourceIndex (rbranch r)=Z
  indexSmall:at2 rInversionIndexPR A r≤ₚO

theorem unaryInversionSmall (A r:M)(n4:rtag r≠lit 4):
    at2 rInversionIndexPR A r≤ₚO := by
  rw [rInversionIndexExact]
  by_cases t:rtag r=lit 2
  · rw [ite_eq_left t];split
    · exact leZ _
    · exact leR _
  · rw [ite_eq_right t,ite_eq_right n4];exact leZ _

theorem rUnaryMatch (A p j r:M)(v:signedValid A)(pr:rPrincipal A r)
    (n4:rtag r≠lit 4)(sh:ruleShape p j r):UnaryMatch A r := by
  obtain ⟨e,tags⟩:=(rPrincipalExact _ _).mp pr
  have ts:rtag r=lit 2∨rtag r=lit 5:=by rcases tags with t|t|t;exact .inl t;exact False.elim (n4 t);exact .inr t
  have nz:rtag r≠Z:=by rcases ts with t|t <;> rw [t];exact numeralNe 2 0 (by decide);exact numeralNe 5 0 (by decide)
  have n6:rtag r≠lit 6:=by rcases ts with t|t <;> rw [t];exact numeralNe 2 6 (by decide);exact numeralNe 5 6 (by decide)
  have n7:rtag r≠lit 7:=by rcases ts with t|t <;> rw [t];exact numeralNe 2 7 (by decide);exact numeralNe 5 7 (by decide)
  have hs:=(tagLogicalShape _ _ _ nz n6 n7).mp sh
  have vt:viewTag A Z=rtag r:=by rw [←e];exact hs.1.2.2
  have pc:=principalCases A Z v (fun z=>nz (vt.symm.trans z))
  rw [vt] at pc
  generalize et:rtag r=t at pc
  cases pc with
  | impPos a b =>
    have br:=hs.2
    simp only [e,et,show (lit 2:M)≠O from numeralNe 2 1 (by decide),ite_false,ite_true,
      viewLeft,viewRight,principalImpPos,pv,fstPair,sndPair] at br
    have m:=rMatchImp a b r v et br
    refine ⟨m.1,m.2.1,m.2.2,?_,?_,unaryInversionSmall _ _ n4⟩
    · left;rw [flipPos,viewTag,principalImpNeg,pv,fstPair];rfl
    · rcases br with br|br
      · rw [br,cutResourceNeg]
      · rw [br,cutResourcePos]
  | impNeg a b =>
    exact False.elim (ts.elim (fun t=>numeralNe 1 2 (by decide) (et.symm.trans t)) (fun t=>numeralNe 1 5 (by decide) (et.symm.trans t)))
  | notPos a =>
    have br:=hs.2
    simp only [e,et,show (lit 5:M)≠O from numeralNe 5 1 (by decide),numeralNe 5 2 (by decide),
      numeralNe 5 3 (by decide),numeralNe 5 4 (by decide),ite_false,ite_true,viewLeft,principalNegPos,pv,fstPair,sndPair] at br
    have m:=rMatchNegPos a r v et br
    refine ⟨m.1,m.2.1,m.2.2,?_,by rw [br,cutResourceNeg],unaryInversionSmall _ _ n4⟩
    exact .inr (.inr (by rw [flipPos,viewTag,principalNegNeg,pv,fstPair]))
  | notNeg a =>
    have br:=hs.2
    simp only [e,et,show (lit 5:M)≠O from numeralNe 5 1 (by decide),numeralNe 5 2 (by decide),
      numeralNe 5 3 (by decide),numeralNe 5 4 (by decide),ite_false,ite_true,viewLeft,principalNegNeg,pv,fstPair,sndPair] at br
    have m:=rMatchNegNeg a r v et br
    refine ⟨m.1,m.2.1,m.2.2,?_,by rw [br,cutResourcePos],unaryInversionSmall _ _ n4⟩
    exact .inr (.inr (by rw [flipNeg,viewTag,principalNegPos,pv,fstPair]))
  | allPos x a =>
    exact False.elim (ts.elim (fun t=>numeralNe 3 2 (by decide) (et.symm.trans t)) (fun t=>numeralNe 3 5 (by decide) (et.symm.trans t)))
  | allNeg x a =>
    exact False.elim (n4 et)

structure ExistMatch (A r:M):Prop where
  matching:branchOf (flipM A) (rwitness r)=flipM (viewLeft A (rwitness r))
  inv:viewTag (flipM A) (rwitness r)=lit 3
  lower:lowerPair A (viewLeft A (rwitness r))
  resourceZero:cutResourceIndex (flipM (viewLeft A (rwitness r)))=Z

theorem rExistMatch (A p j r:M)(v:signedValid A)(pr:rPrincipal A r)(t4:rtag r=lit 4)
    (sh:ruleShape p j r):ExistMatch A r := by
  obtain ⟨e,_⟩:=(rPrincipalExact _ _).mp pr
  have hs:=localLogical p j r sh (by rw [t4];exact numeralNe 4 0 (by decide))
    (by rw [t4];exact numeralNe 4 6 (by decide)) (by rw [t4];exact numeralNe 4 7 (by decide))
  have t:viewTag A Z=lit 4:=by rw [←e,hs.2.2,t4]
  have pc:=principalCases A Z v (by rw [t];exact numeralNe 4 0 (by decide))
  rw [t] at pc
  generalize et:(lit 4:M)=tag at pc
  cases pc with
  | impPos a b =>exact False.elim (numeralNe 4 2 (by decide) et)
  | impNeg a b =>exact False.elim (numeralNe 4 1 (by decide) et)
  | notPos a =>exact False.elim (numeralNe 4 5 (by decide) et)
  | notNeg a =>exact False.elim (numeralNe 4 5 (by decide) et)
  | allPos x a =>exact False.elim (numeralNe 4 3 (by decide) et)
  | allNeg x a =>
    have m:=rMatchExist x a (rwitness r) v
    refine ⟨m.1,m.2.1,m.2.2,?_⟩
    rw [viewLeft,principalAllNeg,pv,sndPair,fstPair,flipNeg,cutResourcePos]
#print axioms rUnaryMatch
#print axioms rExistMatch
end PALogic.Spec.PA.Signed.Preproof
