import OrdinalAnalysisAdaptersBuchholzPi11Proof436.HistoryCodeModel
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3000000
namespace Aperture.PRA.ParameterFreeHistoryModel
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows Aperture.PRA.ParameterFreePathModel
open ParameterFreeReaders.Numeric (runtimePR legalPR historyPR augmentedHistoryPR configCode)
open ParameterFreeReaders.Numeric.HistoryCone (endpointPR firstLabelPR)
open scoped Aperture.PRA.Packed
attribute [local instance] Classical.propDecidable
variable {M : Type} [Ops M] [Model M] {p : PR 3} {t : ParameterFreeReaders.Term}

theorem predInject {h z : M} (hh:h≠Z) (hz:z≠Z) (he:P h=P z) : h=z := by rw [←pos hh,←pos hz,he]

theorem reachValidM {h c : M} (hr:reachM p t h c) : validM p t h := ⟨hr.1,fun e=>Equations.nz _ (hr.2.symm.trans e)⟩

theorem endpointReachM {h : M} (hv:validM p t h) : reachM p t h (at1 (endpointPR p t) h) := by
  refine ⟨hv.1,?_⟩
  rw [endpointEval,pos hv.2]

theorem childWordM (h i : M) : P (childM h i)=appendM (P h) (consN i Z) := by rw [childM,predS]

theorem childPosM (h i : M) : childM h i≠Z := by unfold childM;exact Equations.nz _

theorem childStepM {h c i : M} (hr:reachM p t h c) :
    at1 (legalPR p t) (P (childM h i))=at2 (runtimePR p) c i := by
  rw [childWordM,legalM,runValueAppend,←legalM,hr.2,runValueCons _ _ _ _ (Equations.nz _),predS,runValueNil]

theorem prefixValidM {h : M} (hh:h≠Z) {r : M} (hz:validM p t (S (appendM (P h) r))) : validM p t h := by
  refine ⟨hh,?_⟩
  intro he
  have hn:=hz.2
  rw [predS,legalM,runValueAppend,←legalM,he,runValueZero] at hn
  exact hn rfl

theorem rootReachM (p : PR 3) (t : ParameterFreeReaders.Term) :
    reachM (M:=M) p t (S Z) (lit (configCode (.eval t [] .done))) := by
  refine ⟨Equations.nz _,?_⟩
  rw [predS,legalM,runValueNil,initialM];rfl

theorem coneReflM {h : M} (hh:validM p t h) : coneM p t h h := ⟨hh,hh,Z,(appendRightNil _).symm⟩

theorem rootConeM {z : M} (hz:validM p t z) : coneM p t (S Z) z := by
  refine ⟨reachValidM (rootReachM p t),hz,P z,?_⟩
  rw [predS,appendNilM]

theorem coneTransM {h z x : M} (h1:coneM p t h z) (h2:coneM p t z x) : coneM p t h x := by
  obtain ⟨hh,_,r,hr⟩:=h1
  obtain ⟨_,hx,s,hs⟩:=h2
  exact ⟨hh,hx,appendM r s,by rw [hs,hr,appendAssoc]⟩

theorem coneSplitM {h z : M} (hc:coneM p t h z) (hne:z≠h) :
    branchM p t h z (at2 firstLabelPR h z) := by
  obtain ⟨hh,hz,r,hr⟩:=hc
  have hn:r≠Z := by intro e;rw [e,appendRightNil] at hr;exact hne (predInject hz.1 hh.1 hr)
  obtain ⟨i,v,he⟩:=(splitWord r).resolve_left hn
  rw [he] at hr
  have hi:at2 firstLabelPR h z=i := by rw [labelEval,hr,dropAppend,headCons]
  rw [hi]
  have hword:P z=appendM (P (childM h i)) v := by
    rw [hr,childWordM,appendAssoc,appendConsM,appendNilM]
  refine ⟨?_,hz,v,hword⟩
  apply prefixValidM (childPosM _ _)
  have hh': z=S (appendM (P (childM h i)) v) := by rw [←hword,pos hz.1]
  rwa [←hh']

theorem branchWithinM {h z i : M} (hh:validM p t h) (hb:branchM p t h z i) : coneM p t h z := by
  obtain ⟨_,hz,r,hr⟩:=hb
  exact ⟨hh,hz,consN i r,by rw [hr,childWordM,appendAssoc,appendConsM,appendNilM]⟩

theorem lowerValidM {h z : M} (hh:validM p t h) (hz:validM p t z) :
    lowerM p t z h ↔ kbM (P z) (P h)=S Z := by
  unfold lowerM validM at *
  rw [augmentedEval,ite_eq_right hz.1,ite_eq_right hh.1,historyEval,ite_eq_right hz.2,ite_eq_right hh.2]

theorem coneLowerM {h z : M} (hc:coneM p t h z) (hne:z≠h) : lowerM p t z h := by
  obtain ⟨hh,hz,r,hr⟩:=hc
  apply (lowerValidM hh hz).mpr
  rw [hr]
  apply kbProperPrefix
  intro he;rw [he,appendRightNil] at hr;exact hne (predInject hz.1 hh.1 hr)

theorem lowerNonzero {a b : M} (h:lowerM p t a b) : a≠Z := by
  intro e;unfold lowerM at h;rw [e,augmentedEval,ite_eq_left rfl] at h;exact Equations.nz _ h.symm

theorem lowerTopM {a : M} (ha:a≠Z) : lowerM p t a Z := by
  unfold lowerM;rw [augmentedEval,ite_eq_right ha,ite_eq_left rfl]

theorem lowerTransM {a b c : M} (hab:lowerM p t a b) (hbc:lowerM p t b c) : lowerM p t a c := by
  have ha:=lowerNonzero hab
  have hb:=lowerNonzero hbc
  by_cases hc:c=Z
  · rw [hc];exact lowerTopM ha
  · unfold lowerM at *
    rw [augmentedEval,ite_eq_right ha,ite_eq_right hb,historyEval] at hab
    rw [augmentedEval,ite_eq_right hb,ite_eq_right hc,historyEval] at hbc
    rw [augmentedEval,ite_eq_right ha,ite_eq_right hc,historyEval]
    by_cases h1:at1 (legalPR p t) (P a)=Z <;>
      by_cases h2:at1 (legalPR p t) (P b)=Z <;> by_cases h3:at1 (legalPR p t) (P c)=Z <;>
      simp only [h1,h2,h3,ite_true,ite_false] at hab hbc ⊢
    all_goals try { exact False.elim (Equations.nz _ hab.symm) }
    all_goals try { exact False.elim (Equations.nz _ hbc.symm) }
    · have h12 : P a<ₚ P b := by by_cases he:P a<ₚ P b; exact he; rw [ite_eq_right he] at hab; exact False.elim (Equations.nz _ hab.symm)
      have h23 : P b<ₚ P c := by by_cases he:P b<ₚ P c; exact he; rw [ite_eq_right he] at hbc; exact False.elim (Equations.nz _ hbc.symm)
      have hh : P a<ₚ P c := leTrans h12 (leTrans (leStep _) h23)
      rw [ite_eq_left hh]
    · exact kbTrans _ _ _ hab hbc

theorem lowerIrreflM (a : M) : ¬lowerM p t a a := by
  unfold lowerM
  rw [augmentedEval]
  by_cases ha:a=Z
  · rw [ite_eq_left ha];exact Equations.nz _ |>.symm
  · rw [ite_eq_right ha,ite_eq_right ha,historyEval]
    by_cases h:at1 (legalPR p t) (P a)=Z
    · rw [ite_eq_left h,ite_eq_left h,ite_eq_right (notLT _)];exact Equations.nz _ |>.symm
    · rw [ite_eq_right h,ite_eq_right h,kbIrrefl];exact Equations.nz _ |>.symm

theorem branchBelowM {h z x i j : M} (hi:branchM p t h z i) (hj:branchM p t h x j) (hij:i<ₚ j) : lowerM p t z x := by
  obtain ⟨_,hz,r,hr⟩:=hi
  obtain ⟨_,hx,s,hs⟩:=hj
  apply (lowerValidM hx hz).mpr
  rw [hr,hs,childWordM,childWordM,appendAssoc,appendAssoc,appendConsM,appendNilM,appendConsM,appendNilM]
  exact kbPrefixLt _ _ _ _ _ hij

theorem branchLabelLessM {parent z i j : M} (hi:branchM p t parent z i) (hj:validM p t (childM parent j))
    (hlo:lowerM p t z (childM parent j)) (hout:¬coneM p t (childM parent j) z) : i<ₚ j := by
  rcases leOrLt i j with hle|hlt
  · rcases ltOrEq hle with hlt|heq
    · exact hlt
    · subst j;exact False.elim (hout hi)
  · have parent' := branchBelowM (z:=childM parent j) (x:=z) (i:=j) (j:=i) (show branchM p t parent (childM parent j) j from coneReflM hj) hi hlt
    exact False.elim (lowerIrreflM z (lowerTransM hlo parent'))

theorem childNeM (h i : M) : childM h i≠h := by
  intro he
  have hw:=congrArg P he
  rw [childWordM] at hw
  have e := congrArg width hw
  rw [appendWidthM,widthCons,widthNil,addS,addZ] at e
  exact notLT _ (show S (width (P h))≤ₚ width (P h) by rw [e];exact leR _)

theorem childConeM {h i : M} (hh:validM p t h) (hc:validM p t (childM h i)) : coneM p t h (childM h i) :=
  ⟨hh,hc,consN i Z,childWordM h i⟩

theorem childOutsideSplitM {h z i : M} (hh:validM p t h) (hc:validM p t (childM h i))
    (hout:outsideM p t (childM h i) z) : outsideM p t h z ∨
    (branchM p t h z (at2 firstLabelPR h z) ∧ at2 firstLabelPR h z<ₚ i) := by
  have hlo:=lowerTransM hout.1 (coneLowerM (childConeM hh hc) (childNeM h i))
  by_cases hz:coneM p t h z
  · have hne:z≠h := fun e=>lowerIrreflM h (e ▸ hlo)
    have hb:=coneSplitM hz hne
    exact Or.inr ⟨hb,branchLabelLessM hb hc hout.1 hout.2⟩
  · exact Or.inl ⟨hlo,hz⟩

theorem invalidPredecessorM {z y : M} (hz:z≠Z) (hv:¬validM p t z) (h:lowerM p t y z) :
    y≠Z ∧ ¬validM p t y ∧ y<ₚ z := by
  have hy:=lowerNonzero h
  have hz' : at1 (legalPR p t) (P z)=Z := Classical.byContradiction (fun he=>hv ⟨hz,he⟩)
  unfold lowerM at h
  rw [augmentedEval,ite_eq_right hy,ite_eq_right hz,historyEval,ite_eq_left hz'] at h
  by_cases hy':at1 (legalPR p t) (P y)=Z
  · rw [ite_eq_left hy'] at h
    have hlt : P y<ₚ P z := by by_cases he:P y<ₚ P z; exact he; rw [ite_eq_right he] at h; exact False.elim (Equations.nz _ h.symm)
    refine ⟨hy,fun e=>e.2 hy',?_⟩
    have k:=leSucc hlt
    rw [pos hy,pos hz] at k
    exact k
  · rw [ite_eq_right hy',ite_eq_left hz'] at h; exact False.elim (Equations.nz _ h.symm)

#print axioms reachValidM
#print axioms childStepM
#print axioms coneSplitM
#print axioms lowerTransM
#print axioms childOutsideSplitM
#print axioms invalidPredecessorM
end Aperture.PRA.ParameterFreeHistoryModel
