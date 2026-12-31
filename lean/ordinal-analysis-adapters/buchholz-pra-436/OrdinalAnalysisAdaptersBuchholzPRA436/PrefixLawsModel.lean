import OrdinalAnalysisAdaptersBuchholzPRA436.MemberModel

/-! Native prefix-extension, member and legality leaves in every PRA model. -/
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.PRAModel
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open scoped Aperture.PRA.Packed
attribute [local instance] Classical.propDecidable
variable {M : Type} [Ops M] [Model M]
omit [Ops M] [Model M] in
private theorem push0 {n : Nat} (x : M) (v : Fin n→M) : push x v 0=x := rfl
omit [Ops M] [Model M] in
private theorem push1 {n : Nat} (x y : M) (v : Fin n→M) : push x (push y v) 1=y := rfl
omit [Ops M] [Model M] in
private theorem push2 {n : Nat} (x y z : M) (v : Fin n→M) : push x (push y (push z v)) 2=z := rfl

theorem prefixModel (u z : M) :
    at2 prefixPR u z=Aperture.PRA.O ↔ at2 termAppendPR u (at2 termDropPR (at1 termLengthPR u) z)=z := by
  unfold at2 prefixPR
  rw [eqIfE']
  simp only [twoE,oneE,Equations.proj,push0,push1,incE,Equations.zero]
  change (if at2 termAppendPR u (at2 termDropPR (at1 termLengthPR u) z)=z then Aperture.PRA.O else Z)=Aperture.PRA.O ↔ _
  split <;> rename_i h
  · exact iff_of_true rfl h
  · exact iff_of_false (fun e=>Equations.nz _ e.symm) h

theorem prefixAppend (u v : M) : at2 prefixPR u (at2 termAppendPR u v)=Aperture.PRA.O := by
  apply (prefixModel _ _).mpr
  rw [termDropAppendModel]

theorem extLEValue (p u z : M) :
    let v := at2 termDropPR (at1 termLengthPR u) z
    at3 extLEPR p u z=
      if at2 termAppendPR u v=z then
        if v=Z then Aperture.PRA.O else
        if at1 principalHeadPR v=p then Aperture.PRA.O else at2 principalComparePR (at1 principalHeadPR v) p
      else Z := by
  unfold at3 extLEPR
  rw [eqIfE']
  simp only [chooseE,eqIfE',twoE,oneE,Equations.proj,push0,push1,push2,incE,Equations.zero]
  let v := at2 termDropPR (at1 termLengthPR u) z
  change (if at2 termAppendPR u v=z then
    cond v Aperture.PRA.O (if at1 principalHeadPR v=p then Aperture.PRA.O else at2 principalComparePR (at1 principalHeadPR v) p)
    else Z)=(if at2 termAppendPR u v=z then
      if v=Z then Aperture.PRA.O else if at1 principalHeadPR v=p then Aperture.PRA.O else at2 principalComparePR (at1 principalHeadPR v) p else Z)
  by_cases h : v=Z
  · rw [h,condZ,ite_eq_left rfl]
  · rw [condNZ h]
    change _=(if at2 termAppendPR u v=z then
      if v=Z then Aperture.PRA.O else if at1 principalHeadPR v=p then Aperture.PRA.O else at2 principalComparePR (at1 principalHeadPR v) p else Z)
    rw [ite_eq_right h]

theorem extLEOfGraphM (u p v z : M) (h : at3 prefixExtensionPR u p v=z) :
    at3 extLEPR p u z=Aperture.PRA.O := by
  rw [prefixExtensionValue,singletonAppend] at h
  rw [←h,extLEValue]
  rw [termDropAppendModel,ite_eq_left rfl]
  rw [ite_eq_right (show node (Packed.F p) (Packed.G p) v≠Z from Equations.nz _),principalHeadNode,decodePair,ite_eq_left rfl]

private def memberAppendCheck : PR 2 :=
  let t : PR 2 := .proj 0
  let p := one first (.proj 1)
  let u := one second (.proj 1)
  let yes := inc (.zero : PR 2)
  let hit := two principalMemberPR p (two termAppendPR t u)
  eqIf (two principalMemberPR p t) yes (eqIf hit yes yes .zero)
    (eqIf (two principalMemberPR p u) yes (eqIf hit yes yes .zero) yes)

private theorem memberAppendExact (t p u : M) :
    at2 memberAppendCheck t (pairN p u)=Aperture.PRA.O ↔
      (at2 principalMemberPR p t=Aperture.PRA.O ∨ at2 principalMemberPR p u=Aperture.PRA.O →
       at2 principalMemberPR p (at2 termAppendPR t u)=Aperture.PRA.O) := by
  unfold at2 memberAppendCheck
  simp only [eqIfE',oneE,twoE,fE,gE,Equations.proj,push0,push1,fstPair,sndPair,incE,Equations.zero]
  change (if at2 principalMemberPR p t=Aperture.PRA.O then
    (if at2 principalMemberPR p (at2 termAppendPR t u)=Aperture.PRA.O then Aperture.PRA.O else Z)
    else if at2 principalMemberPR p u=Aperture.PRA.O then
    (if at2 principalMemberPR p (at2 termAppendPR t u)=Aperture.PRA.O then Aperture.PRA.O else Z)
    else Aperture.PRA.O)=Aperture.PRA.O ↔ _
  by_cases a : at2 principalMemberPR p t=Aperture.PRA.O
  · rw [ite_eq_left a]
    split <;> rename_i h
    · exact iff_of_true rfl (fun _=>h)
    · exact iff_of_false (fun e=>Equations.nz _ e.symm) (fun e=>h (e (.inl a)))
  · rw [ite_eq_right a]
    by_cases b : at2 principalMemberPR p u=Aperture.PRA.O
    · rw [ite_eq_left b]
      split <;> rename_i h
      · exact iff_of_true rfl (fun _=>h)
      · exact iff_of_false (fun e=>Equations.nz _ e.symm) (fun e=>h (e (.inr b)))
    · rw [ite_eq_right b]
      exact iff_of_true rfl (fun e=>False.elim (e.elim a b))

theorem memberAppend (t p u : M)
    (h : at2 principalMemberPR p t=Aperture.PRA.O ∨ at2 principalMemberPR p u=Aperture.PRA.O) :
    at2 principalMemberPR p (at2 termAppendPR t u)=Aperture.PRA.O := by
  apply (memberAppendExact t p u).mp _ h
  apply strongBool memberAppendCheck (pairN p u)
  intro x ih
  apply (memberAppendExact x p u).mpr
  intro h
  rcases splitNode x with rfl|⟨j,a,s,rfl⟩
  · rw [termAppendZeroLeft]
    rw [principalMemberZero] at h
    exact h.resolve_left (fun e=>Equations.nz _ e.symm)
  rw [termAppendNode,principalMemberNode]
  by_cases e : pairN j a=p
  · rw [ite_eq_left e]
  · rw [ite_eq_right e]
    have ht : at2 principalMemberPR p (node j a s)=at2 principalMemberPR p s := by rw [principalMemberNode,ite_eq_right e]
    rw [ht] at h
    exact (memberAppendExact s p u).mp (ih s (nodeTailLT _ _ _)) h

theorem prefixMemberM (u z p : M) (h : at2 prefixPR u z=Aperture.PRA.O)
    (hu : at2 principalMemberPR p u=Aperture.PRA.O) : at2 principalMemberPR p z=Aperture.PRA.O := by
  rw [← (prefixModel _ _).mp h]
  exact memberAppend _ _ _ (.inl hu)

theorem prefixExtensionMemberM (u p v z : M) (h : at3 prefixExtensionPR u p v=z) :
    at2 principalMemberPR p z=Aperture.PRA.O := by
  rw [←h,prefixExtensionValue,singletonAppend]
  apply memberAppend _ _ _ ∘ Or.inr
  rw [principalMemberNode,decodePair,ite_eq_left rfl]

theorem firstHeadWitnessM (t : M) (h : t≠Z) :
    at2 principalMemberPR (at1 principalHeadPR t) t=Aperture.PRA.O ∧
      at3 extLEPR (at1 principalHeadPR t) Z t=Aperture.PRA.O := by
  rcases splitNode t with hz|⟨j,a,s,rfl⟩
  · exact False.elim (h hz)
  rw [principalHeadNode]
  constructor
  · rw [principalMemberNode,ite_eq_left rfl]
  · apply extLEOfGraphM Z (pairN j a) s _
    rw [prefixExtensionValue,termAppendZeroLeft,singletonAppend,fstPair,sndPair]

private def legalPrefixCheck : PR 2 :=
  let t : PR 2 := .proj 0
  let u : PR 2 := .proj 1
  let yes := inc (.zero : PR 2)
  eqIf (one legalPR (two termAppendPR t u)) yes (eqIf (one legalPR t) yes yes .zero) yes

private theorem legalPrefixExact (t u : M) :
    at2 legalPrefixCheck t u=Aperture.PRA.O ↔
      (at1 legalPR (at2 termAppendPR t u)=Aperture.PRA.O → at1 legalPR t=Aperture.PRA.O) := by
  unfold at2 legalPrefixCheck
  simp only [eqIfE',oneE,twoE,Equations.proj,push0,push1,incE,Equations.zero]
  change (if at1 legalPR (at2 termAppendPR t u)=Aperture.PRA.O then
    (if at1 legalPR t=Aperture.PRA.O then Aperture.PRA.O else Z) else Aperture.PRA.O)=Aperture.PRA.O ↔ _
  split <;> rename_i h
  · split <;> rename_i e
    · exact iff_of_true rfl (fun _=>e)
    · exact iff_of_false (fun z=>Equations.nz _ z.symm) (fun z=>e (z h))
  · exact iff_of_true rfl (fun z=>False.elim (h z))

private theorem legalPrefixHead (j a t u : M)
    (h : at3 headPR j a (at2 termAppendPR t u)=Aperture.PRA.O) :
    at3 headPR j a t=Aperture.PRA.O := by
  rcases splitNode t with rfl|⟨i,b,s,rfl⟩
  · exact headZeroM _ _
  rw [termAppendNode,headNodeM] at h
  rw [headNodeM]
  exact h

theorem legalAppendPrefix (t u : M) (h : at1 legalPR (at2 termAppendPR t u)=Aperture.PRA.O) :
    at1 legalPR t=Aperture.PRA.O := by
  apply (legalPrefixExact t u).mp _ h
  apply strongBool legalPrefixCheck u
  intro x ih
  apply (legalPrefixExact x u).mpr
  intro h
  rcases splitNode x with rfl|⟨j,a,s,rfl⟩
  · exact legalZeroM
  rw [termAppendNode] at h
  have hn : at1 legalPR (node j a (at2 termAppendPR s u))≠Z := fun e=>Equations.nz _ (h.symm.trans e)
  have ⟨ha,hs,ho⟩ := legalChildren _ _ _ hn
  rw [legalNodeM,ite_eq_right ha,ite_eq_right hs,ite_eq_right ho] at h
  have hl := (legalPrefixExact s u).mp (ih s (nodeTailLT _ _ _)) ((legalBool _).resolve_left hs)
  rw [legalNodeM,ite_eq_right ha,ite_eq_right (show at1 legalPR s≠Z from fun e=>Equations.nz _ (hl.symm.trans e)),ite_eq_right ho]
  exact legalPrefixHead _ _ _ _ h

theorem prefixLegalM (u z : M) (h : at2 prefixPR u z=Aperture.PRA.O)
    (hl : at1 legalPR z=Aperture.PRA.O) : at1 legalPR u=Aperture.PRA.O :=
  legalAppendPrefix _ _ ((prefixModel _ _).mp h ▸ hl)

#print axioms extLEOfGraphM
#print axioms prefixMemberM
#print axioms prefixExtensionMemberM
#print axioms firstHeadWitnessM
#print axioms prefixLegalM
end ParameterFreeReaders.Buchholz.PRAModel
