import OrdinalAnalysisAdaptersPAClockReflection436.RawMacroPropositional
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 22000000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.Signed.MacroPrefix.RawFamily
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.Identity
open PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.Certificate.NumericalCheck.Model
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable

theorem allDistTag (p i:M)(n:Nat)(hn:n<6)(hs:stage p=lit n):allDist.tagM p i=match n with |0|1=>lit 8 |2=>lit 3 |3|4=>lit 4 |_=>O:=by
  change F (AllDist.rule p i)=_
  rw [AllDist.ruleRead,viewTag]
  have H:n=0∨n=1∨n=2∨n=3∨n=4∨n=5:=by omega
  rcases H with rfl|rfl|rfl|rfl|rfl|rfl
  · have pe:AllDist.principal p=rawPos (AllDist.root p):=AllDist.principalRead p 0 (by decide) hs
    rw [pe,AllDist.root,principalImpPos,pv,fstPair,ite_eq_left rfl];rfl
  · have pe:AllDist.principal p=rawPos (impN (AllDist.Bm p) (AllDist.Cm p)):=AllDist.principalRead p 1 (by decide) hs
    rw [pe,principalImpPos,pv,fstPair,ite_eq_left rfl];rfl
  · have pe:AllDist.principal p=rawPos (AllDist.Cm p):=AllDist.principalRead p 2 (by decide) hs
    rw [pe,AllDist.Cm,principalAllPos,pv,fstPair,ite_eq_right (litNe 3 2 (by decide))];rfl
  · have pe:AllDist.principal p=rawNeg (AllDist.Bm p):=AllDist.principalRead p 3 (by decide) hs
    rw [pe,AllDist.Bm,principalAllNeg,pv,fstPair,ite_eq_right (litNe 4 2 (by decide))];rfl
  · have pe:AllDist.principal p=rawNeg (AllDist.Am p):=AllDist.principalRead p 4 (by decide) hs
    rw [pe,AllDist.Am,principalAllNeg,pv,fstPair,ite_eq_right (litNe 4 2 (by decide))];rfl
  · have pe:AllDist.principal p=rawNeg (impN (AllDist.bim p) (AllDist.cim p)):=AllDist.principalRead p 5 (by decide) hs
    rw [pe,principalImpNeg,pv,fstPair,ite_eq_right (litNe 1 2 (by decide))];rfl

private theorem allDistTags (p i:M)(h:allDist.valid p):allDist.tagM p i=O∨allDist.tagM p i=lit 3∨allDist.tagM p i=lit 4∨allDist.tagM p i=lit 8:=by
  obtain ⟨n,hn,hs⟩:=belowLit 6 _ ((AllDist.guardExact p).mp h).1
  have H:n=0∨n=1∨n=2∨n=3∨n=4∨n=5:=by omega
  rcases H with rfl|rfl|rfl|rfl|rfl|rfl
  · exact .inr (.inr (.inr (allDistTag p i 0 (by decide) hs)))
  · exact .inr (.inr (.inr (allDistTag p i 1 (by decide) hs)))
  · exact .inr (.inl (allDistTag p i 2 (by decide) hs))
  · exact .inr (.inr (.inl (allDistTag p i 3 (by decide) hs)))
  · exact .inr (.inr (.inl (allDistTag p i 4 (by decide) hs)))
  · exact .inl (allDistTag p i 5 (by decide) hs)

private theorem allDistUniversalWitness (p i:M)(h:allDist.valid p)(t:allDist.tagM p i=lit 3):allDist.witnessM p i=i:=by
  obtain ⟨n,hn,hs⟩:=belowLit 6 _ ((AllDist.guardExact p).mp h).1
  have H:n=0∨n=1∨n=2∨n=3∨n=4∨n=5:=by omega
  rcases H with rfl|rfl|rfl|rfl|rfl|rfl
  · exact False.elim (litNe 8 3 (by decide) ((allDistTag p i 0 (by decide) hs).symm.trans t))
  · exact False.elim (litNe 8 3 (by decide) ((allDistTag p i 1 (by decide) hs).symm.trans t))
  · exact AllDist.witnessRead p i 2 (by decide) hs
  · exact False.elim (litNe 4 3 (by decide) ((allDistTag p i 3 (by decide) hs).symm.trans t))
  · exact False.elim (litNe 4 3 (by decide) ((allDistTag p i 4 (by decide) hs).symm.trans t))
  · exact False.elim (litNe 1 3 (by decide) ((allDistTag p i 5 (by decide) hs).symm.trans t))

private theorem allDistExistMarker (p i r:M)(h:allDist.valid p)(mr:allDist.marked p r)(t:allDist.tagM p i=lit 4):member (absent (allDist.witnessM p i)) r:=by
  obtain ⟨n,hn,hs⟩:=belowLit 6 _ ((AllDist.guardExact p).mp h).1
  have H:n=0∨n=1∨n=2∨n=3∨n=4∨n=5:=by omega
  rcases H with rfl|rfl|rfl|rfl|rfl|rfl
  · exact False.elim (litNe 8 4 (by decide) ((allDistTag p i 0 (by decide) hs).symm.trans t))
  · exact False.elim (litNe 8 4 (by decide) ((allDistTag p i 1 (by decide) hs).symm.trans t))
  · exact False.elim (litNe 3 4 (by decide) ((allDistTag p i 2 (by decide) hs).symm.trans t))
  · have wn:allDist.witnessM p i=saved p:=AllDist.witnessRead p i 3 (by decide) hs
    rw [wn];exact (allDistMarked _ _).mp mr (.inl hs)
  · have wn:allDist.witnessM p i=saved p:=AllDist.witnessRead p i 4 (by decide) hs
    rw [wn];exact (allDistMarked _ _).mp mr (.inr hs)
  · exact False.elim (litNe 1 4 (by decide) ((allDistTag p i 5 (by decide) hs).symm.trans t))

private theorem contMarker (p:M)(n:Nat)(s r:M)(h:(n=3∨n=4)→member (absent s) r):allDist.marked (AllDist.cont p n s) r:=by
  apply (allDistMarked _ _).mpr
  obtain ⟨st,_,_,_,_,sv⟩:=macroFields (lit n:M) (argA p) (argB p) (argC p) (base p) s
  change stage (AllDist.cont p n s)=lit n at st
  change saved (AllDist.cont p n s)=s at sv
  rw [st,sv];intro hs
  exact h (hs.elim (fun e=>.inl (litInjective n 3 e)) (fun e=>.inr (litInjective n 4 e)))

theorem allDistNextMarker (p i r:M)(h:allDist.valid p)(mr:allDist.marked p r)(t:F (allDist.stepM p i)=Z):allDist.marked (G (allDist.stepM p i)) (allDist.updateRoster p i r):=by
  obtain ⟨n,hn,hs⟩:=belowLit 6 _ ((AllDist.guardExact p).mp h).1
  change F (AllDist.advance p i)=Z at t
  change allDist.marked (G (AllDist.advance p i)) (allDist.updateRoster p i r)
  have H:n=0∨n=1∨n=2∨n=3∨n=4∨n=5:=by omega
  rcases H with rfl|rfl|rfl|rfl|rfl|rfl
  · have e:AllDist.advance p i=pairN Z (AllDist.cont p 1 Z):=AllDist.advanceRead p i 0 (by decide) hs
    rw [e,sndPair];apply contMarker;intro hn;omega
  · have e:AllDist.advance p i=pairN Z (AllDist.cont p 2 Z):=AllDist.advanceRead p i 1 (by decide) hs
    rw [e,sndPair];apply contMarker;intro hn;omega
  · have e:AllDist.advance p i=pairN Z (AllDist.cont p 3 i):=AllDist.advanceRead p i 2 (by decide) hs
    have tr:allDist.tagM p i=lit 3:=allDistTag p i 2 (by decide) hs
    rw [e,sndPair,updateRoster,tr,ite_eq_left rfl]
    apply contMarker;intro _;exact memberHead _ _
  · have e:AllDist.advance p i=pairN Z (AllDist.cont p 4 (saved p)):=AllDist.advanceRead p i 3 (by decide) hs
    have tr:allDist.tagM p i=lit 4:=allDistTag p i 3 (by decide) hs
    rw [e,sndPair,updateRoster,tr,ite_eq_right (litNe 4 3 (by decide))]
    apply contMarker;intro _;exact (allDistMarked _ _).mp mr (.inl hs)
  · have e:AllDist.advance p i=pairN Z (AllDist.cont p 5 (saved p)):=AllDist.advanceRead p i 4 (by decide) hs
    rw [e,sndPair];apply contMarker;intro hn;omega
  · have e:AllDist.advance p i=pairN O (AllDist.exit p i (if i=Z then AllDist.bim p else AllDist.cim p)):=AllDist.advanceRead p i 5 (by decide) hs
    rw [e,fstPair] at t;exact False.elim (Equations.nz _ t)

theorem allDistExitZero (p i:M)(h:allDist.valid p)(t:F (allDist.stepM p i)=O):Identity.phM (G (allDist.stepM p i))=Z∧Identity.replyM (G (allDist.stepM p i))=Z:=by
  obtain ⟨n,hn,hs⟩:=belowLit 6 _ ((AllDist.guardExact p).mp h).1
  change F (AllDist.advance p i)=O at t
  change Identity.phM (G (AllDist.advance p i))=Z∧Identity.replyM (G (AllDist.advance p i))=Z
  have H:n=0∨n=1∨n=2∨n=3∨n=4∨n=5:=by omega
  rcases H with rfl|rfl|rfl|rfl|rfl|rfl
  · have e:AllDist.advance p i=pairN Z (AllDist.cont p 1 Z):=AllDist.advanceRead p i 0 (by decide) hs
    rw [e,fstPair] at t;exact False.elim (Equations.nz _ t.symm)
  · have e:AllDist.advance p i=pairN Z (AllDist.cont p 2 Z):=AllDist.advanceRead p i 1 (by decide) hs
    rw [e,fstPair] at t;exact False.elim (Equations.nz _ t.symm)
  · have e:AllDist.advance p i=pairN Z (AllDist.cont p 3 i):=AllDist.advanceRead p i 2 (by decide) hs
    rw [e,fstPair] at t;exact False.elim (Equations.nz _ t.symm)
  · have e:AllDist.advance p i=pairN Z (AllDist.cont p 4 (saved p)):=AllDist.advanceRead p i 3 (by decide) hs
    rw [e,fstPair] at t;exact False.elim (Equations.nz _ t.symm)
  · have e:AllDist.advance p i=pairN Z (AllDist.cont p 5 (saved p)):=AllDist.advanceRead p i 4 (by decide) hs
    rw [e,fstPair] at t;exact False.elim (Equations.nz _ t.symm)
  · have e:AllDist.advance p i=pairN O (AllDist.exit p i (if i=Z then AllDist.bim p else AllDist.cim p)):=AllDist.advanceRead p i 5 (by decide) hs
    rw [e,sndPair,AllDist.exit];exact ⟨(nodeFields _ _ _ _).1,(nodeFields _ _ _ _).2.2.2⟩

theorem allDistLaw :Law allDist M where
  localRule:=AllDist.localRule
  tags:=by intro p i h;rcases allDistTags p i h with z|z|z|z;exact .inl z;exact .inr (.inl z);exact .inr (.inr (.inl z));exact .inr (.inr (.inr (.inr z)))
  allWitness:=allDistUniversalWitness
  exMarker:=allDistExistMarker
  nextMarker:=allDistNextMarker
  exitZero:=allDistExitZero
  countRoom:=by intro p h;change (lit 2:M)≤ₚAllDist.count p;rw [AllDist.countRead];exact macroCountRoom _ _ ((AllDist.guardExact p).mp h).1

theorem allVacuousTag (p i:M)(n:Nat)(hn:n<2)(hs:stage p=lit n):allVacuous.tagM p i=if n=0 then lit 8 else lit 3:=by
  change F (AllVacuous.rule p i)=_
  rw [AllVacuous.ruleRead,viewTag]
  have H:n=0∨n=1:=by omega
  rcases H with rfl|rfl
  · have pe:AllVacuous.principal p=rawPos (AllVacuous.root p):=AllVacuous.principalRead p 0 (by decide) hs
    rw [pe,AllVacuous.root,principalImpPos,pv,fstPair,ite_eq_left rfl];rfl
  · have pe:AllVacuous.principal p=rawPos (AllVacuous.Cm p):=AllVacuous.principalRead p 1 (by decide) hs
    rw [pe,AllVacuous.Cm,principalAllPos,pv,fstPair,ite_eq_right (litNe 3 2 (by decide))];rfl

private theorem allVacuousTags (p i:M)(h:allVacuous.valid p):allVacuous.tagM p i=lit 8∨allVacuous.tagM p i=lit 3:=by
  obtain ⟨n,hn,hs⟩:=belowLit 2 _ ((AllVacuous.guardExact p).mp h).1
  have H:n=0∨n=1:=by omega
  rcases H with rfl|rfl
  · exact .inl (allVacuousTag p i 0 (by decide) hs)
  · exact .inr (allVacuousTag p i 1 (by decide) hs)

theorem allVacuousLaw :Law allVacuous M where
  localRule:=by intro p i h;have r:=AllVacuous.localRule p i h;change MacroLocal AllVacuous.Valid AllVacuous.endWord AllVacuous.count AllVacuous.rule AllVacuous.advance (AllVacuous.principal p) (at2 (.proj 1) p i) p i;unfold at2;rw [Equations.proj];exact r
  tags:=by intro p i h;rcases allVacuousTags p i h with z|z;exact .inr (.inr (.inr (.inr z)));exact .inr (.inl z)
  allWitness:=by intro p i _ _;unfold witnessM allVacuous at2;rw [Equations.proj];rfl
  exMarker:=by intro p i r h _ t;rcases allVacuousTags p i h with z|z
               · rw [z] at t;exact False.elim (litNe 8 4 (by decide) t)
               · rw [z] at t;exact False.elim (litNe 3 4 (by decide) t)
  nextMarker:=by intro p i r _ _ _;exact constantMarked _ rfl _ _
  exitZero:=by
    intro p i h t
    obtain ⟨n,hn,hs⟩:=belowLit 2 _ ((AllVacuous.guardExact p).mp h).1
    change F (AllVacuous.advance p i)=O at t
    change Identity.phM (G (AllVacuous.advance p i))=Z∧Identity.replyM (G (AllVacuous.advance p i))=Z
    have H:n=0∨n=1:=by omega
    rcases H with rfl|rfl
    · have e:AllVacuous.advance p i=pairN Z (AllVacuous.cont p):=AllVacuous.advanceRead p i 0 (by decide) hs
      rw [e,fstPair] at t;exact False.elim (Equations.nz _ t.symm)
    · have e:AllVacuous.advance p i=pairN O (AllVacuous.exit p i):=AllVacuous.advanceRead p i 1 (by decide) hs
      rw [e,sndPair,AllVacuous.exit];exact ⟨(nodeFields _ _ _ _).1,(nodeFields _ _ _ _).2.2.2⟩
  countRoom:=by intro p h;change (lit 2:M)≤ₚAllVacuous.count p;rw [AllVacuous.countRead];exact macroCountRoom _ _ (leTrans ((AllVacuous.guardExact p).mp h).1 (macroLitLe 2 6 (by decide)))
#print axioms allDistLaw
#print axioms allVacuousLaw
end PALogic.Spec.PA.Signed.MacroPrefix.RawFamily
