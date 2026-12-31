import OrdinalAnalysisAdaptersBuchholzPRA436.PrefixLawsModel
import OrdinalAnalysisAdaptersBuchholzPRA436.BuchholzOrderPRA

/-! Actual principal-sector arithmetic in arbitrary PRA models. -/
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

private theorem isOneNeZero {v : M} (h : v=Aperture.PRA.O) : v≠Z := fun e=>Equations.nz Z (h.symm.trans e)

private def memberFirstCheck : PR 2 :=
  let t : PR 2 := .proj 0
  let p := one first (.proj 1)
  let j := one first (one second (.proj 1))
  let u := one second (one second (.proj 1))
  let yes := inc (.zero : PR 2)
  eqIf (two principalMemberPR p t) yes (eqIf (three firstGeneratorPR t j u) yes yes .zero) yes

private theorem memberFirstExact (t p j u : M) :
    at2 memberFirstCheck t (pairN p (pairN j u))=Aperture.PRA.O ↔
      (at2 principalMemberPR p t=Aperture.PRA.O → at3 firstGeneratorPR t j u=Aperture.PRA.O) := by
  unfold at2 memberFirstCheck
  simp only [eqIfE',twoE,threeE,oneE,fE,gE,Equations.proj,push0,push1,fstPair,sndPair,incE,Equations.zero]
  change (if at2 principalMemberPR p t=Aperture.PRA.O then
    (if at3 firstGeneratorPR t j u=Aperture.PRA.O then Aperture.PRA.O else Z) else Aperture.PRA.O)=Aperture.PRA.O ↔ _
  split <;> rename_i h
  · split <;> rename_i e
    · exact iff_of_true rfl (fun _=>e)
    · exact iff_of_false (fun z=>Equations.nz _ z.symm) (fun z=>e (z h))
  · exact iff_of_true rfl (fun z=>False.elim (h z))

theorem memberFirst (t i a j u : M)
    (b : (i=j ∧ a=u) ∨ (j<ₚ i ∧ at3 firstGeneratorPR a j u=Aperture.PRA.O))
    (h : at2 principalMemberPR (pairN i a) t=Aperture.PRA.O) :
    at3 firstGeneratorPR t j u=Aperture.PRA.O := by
  apply (memberFirstExact t (pairN i a) j u).mp _ h
  apply strongBool memberFirstCheck (pairN (pairN i a) (pairN j u))
  intro x ih
  apply (memberFirstExact x (pairN i a) j u).mpr
  intro h
  rcases splitNode x with rfl|⟨k,c,s,rfl⟩
  · rw [principalMemberZero] at h
    exact False.elim (Equations.nz _ h.symm)
  rw [firstGeneratorNodeM]
  by_cases htail : at3 firstGeneratorPR s j u=Z
  · rw [ite_eq_left htail]
    rw [principalMemberNode] at h
    by_cases hp : pairN k c=pairN i a
    · have hk := congrArg Packed.F hp
      have hc := congrArg Packed.G hp
      rw [fstPair,fstPair] at hk
      rw [sndPair,sndPair] at hc
      subst k
      subst c
      rcases b with ⟨rfl,rfl⟩|⟨hl,ho⟩
      · rw [ite_eq_left rfl,ite_eq_left rfl]
      · rw [ite_eq_right (Ne.symm (ltNe hl)),ite_eq_left hl,ho]
    · rw [ite_eq_right hp] at h
      have hl := (memberFirstExact s (pairN i a) j u).mp (ih s (nodeTailLT _ _ _)) h
      exact False.elim (isOneNeZero hl htail)
  · rw [ite_eq_right htail]

private def memberLegalCheck : PR 2 :=
  let t : PR 2 := .proj 0
  let p : PR 2 := .proj 1
  let i := one first p
  let a := one second p
  let yes := inc (.zero : PR 2)
  eqIf (one legalPR t) yes
    (eqIf (two principalMemberPR p t) yes
      (eqIf (one legalPR a) yes (eqIf (two OPR i a) yes yes .zero) .zero) yes) yes

private theorem memberLegalExact (t i a : M) :
    at2 memberLegalCheck t (pairN i a)=Aperture.PRA.O ↔
      (at1 legalPR t=Aperture.PRA.O → at2 principalMemberPR (pairN i a) t=Aperture.PRA.O →
       at1 legalPR a=Aperture.PRA.O ∧ at2 OPR i a=Aperture.PRA.O) := by
  unfold at2 memberLegalCheck
  simp only [eqIfE',twoE,oneE,fE,gE,Equations.proj,push0,push1,fstPair,sndPair,incE,Equations.zero]
  change (if at1 legalPR t=Aperture.PRA.O then
    (if at2 principalMemberPR (pairN i a) t=Aperture.PRA.O then
      (if at1 legalPR a=Aperture.PRA.O then (if at2 OPR i a=Aperture.PRA.O then Aperture.PRA.O else Z) else Z)
      else Aperture.PRA.O) else Aperture.PRA.O)=Aperture.PRA.O ↔ _
  split <;> rename_i h
  · split <;> rename_i g
    · split <;> rename_i a'
      · split <;> rename_i o'
        · exact iff_of_true rfl (fun _ _=>⟨a',o'⟩)
        · exact iff_of_false (fun z=>Equations.nz _ z.symm) (fun z=>o' (z h g).2)
      · exact iff_of_false (fun z=>Equations.nz _ z.symm) (fun z=>a' (z h g).1)
    · exact iff_of_true rfl (fun _ z=>False.elim (g z))
  · exact iff_of_true rfl (fun z=>False.elim (h z))

theorem memberLegal (t i a : M) (h : at1 legalPR t=Aperture.PRA.O)
    (g : at2 principalMemberPR (pairN i a) t=Aperture.PRA.O) :
    at1 legalPR a=Aperture.PRA.O ∧ at2 OPR i a=Aperture.PRA.O := by
  apply (memberLegalExact t i a).mp _ h g
  apply strongBool memberLegalCheck (pairN i a)
  intro x ih
  apply (memberLegalExact x i a).mpr
  intro h g
  rcases splitNode x with rfl|⟨j,b,s,rfl⟩
  · rw [principalMemberZero] at g
    exact False.elim (Equations.nz _ g.symm)
  have ⟨hb,hs,ho⟩ := legalChildren _ _ _ (isOneNeZero h)
  rw [principalMemberNode] at g
  by_cases e : pairN j b=pairN i a
  · have hj := congrArg Packed.F e
    have hb' := congrArg Packed.G e
    rw [fstPair,fstPair] at hj
    rw [sndPair,sndPair] at hb'
    subst j; subst b
    exact ⟨(legalBool _).resolve_left hb,(OPRBool _ _).resolve_left ho⟩
  · rw [ite_eq_right e] at g
    exact (memberLegalExact s i a).mp (ih s (nodeTailLT _ _ _)) ((legalBool _).resolve_left hs) g

theorem principalCompareValue (p q : M) :
    at2 principalComparePR p q=at2 comparePR (at1 singletonPR p) (at1 singletonPR q) := by
  unfold at2 principalComparePR
  simp only [twoE,oneE,Equations.proj,push0,push1]
  rfl

theorem principalTrans (p q r : M) (h : at2 principalComparePR p q=Aperture.PRA.O)
    (k : at2 principalComparePR q r=Aperture.PRA.O) : at2 principalComparePR p r=Aperture.PRA.O := by
  rw [principalCompareValue] at h k ⊢
  exact cmpTransitive _ _ _ h k

theorem principalLex (i a j b : M) :
    at2 principalComparePR (pairN i a) (pairN j b)=Aperture.PRA.O ↔
      i<ₚ j ∨ (i=j ∧ at2 comparePR a b=Aperture.PRA.O) := by
  rw [principalCompareValue,singletonM,singletonM]
  rcases leOrLt i j with h|h
  · rcases ltOrEq h with h|h
    · rw [compareHeadLT _ _ _ _ _ _ h]
      exact iff_of_true rfl (.inl h)
    · subst j
      by_cases he : a=b
      · subst b
        rw [cmpIrrefl]
        exact iff_of_false (fun e=>Equations.nz _ e.symm)
          (fun z=>z.elim (notLT _) (fun k=>Equations.nz _ (k.2.symm.trans (cmpIrrefl a))))
      · rw [cmpSameArg _ _ _ _ _ he]
        exact ⟨fun h=>.inr ⟨rfl,h⟩,fun h=>h.elim (fun h=>False.elim (notLT _ h)) And.right⟩
  · rw [compareHeadGT _ _ _ _ _ _ h]
    exact iff_of_false (fun e=>Equations.nz _ e.symm) (fun e=>e.elim
      (fun k=>notLT _ (leTrans h (leTrans (leStep _) k)))
      (fun k=>notLT _ (k.1 ▸ h)))

theorem headBelowSingle (i a t j b : M)
    (h : at2 comparePR (node i a t) (node j b Z)=Aperture.PRA.O) :
    at2 principalComparePR (pairN i a) (pairN j b)=Aperture.PRA.O := by
  apply (principalLex _ _ _ _).mpr
  rcases leOrLt i j with h'|h'
  · rcases ltOrEq h' with l|e
    · exact .inl l
    · subst j
      by_cases he : a=b
      · subst b
        rw [cmpSameTail] at h
        rcases splitNode t with rfl|⟨k,c,s,rfl⟩
        · rw [cmpZeroZero] at h; exact False.elim (Equations.nz _ h.symm)
        · rw [cmpNodeZero] at h; exact False.elim (Equations.nz _ h.symm)
      · rw [cmpSameArg _ _ _ _ _ he] at h
        exact .inr ⟨rfl,h⟩
  · rw [compareHeadGT _ _ _ _ _ _ h'] at h
    exact False.elim (Equations.nz _ h.symm)


theorem headToSingle (i a t j b : M)
    (h : at2 principalComparePR (pairN i a) (pairN j b)=Aperture.PRA.O) :
    at2 comparePR (node i a t) (node j b Z)=Aperture.PRA.O := by
  rcases (principalLex _ _ _ _).mp h with hl|⟨rfl,hl⟩
  · exact compareHeadLT _ _ _ _ _ _ hl
  · have ne : a≠b := by
      intro e; subst b; rw [cmpIrrefl] at hl; exact Equations.nz _ hl.symm
    rw [cmpSameArg _ _ _ _ _ ne]
    exact hl

theorem nextHeadLe (i a j b t : M) (h : at3 headPR i a (node j b t)=Aperture.PRA.O) :
    pairN j b=pairN i a ∨ at2 principalComparePR (pairN j b) (pairN i a)=Aperture.PRA.O := by
  rw [headNodeM] at h
  by_cases hl : j<ₚ i
  · exact .inr ((principalLex _ _ _ _).mpr (.inl hl))
  rw [ite_eq_right hl] at h
  by_cases he : i=j
  · subst j
    rw [ite_eq_left rfl] at h
    by_cases e : a=b
    · subst b; exact .inl rfl
    · rw [ite_eq_right e] at h
      exact .inr ((principalLex _ _ _ _).mpr (.inr ⟨rfl,h⟩))
  · rw [ite_eq_right he] at h
    exact False.elim (Equations.nz _ h.symm)

theorem legalTailBelowSingle (i a t j b : M) (h : at1 legalPR (node i a t)=Aperture.PRA.O)
    (h' : at2 comparePR (node i a t) (node j b Z)=Aperture.PRA.O) :
    at2 comparePR t (node j b Z)=Aperture.PRA.O := by
  have ⟨ha,ht,ho⟩ := legalChildren _ _ _ (isOneNeZero h)
  rw [legalNodeM,ite_eq_right ha,ite_eq_right ht,ite_eq_right ho] at h
  rcases splitNode t with rfl|⟨k,c,s,rfl⟩
  · exact cmpZeroNode _ _ _
  have hl := headBelowSingle _ _ _ _ _ h'
  rcases nextHeadLe _ _ _ _ _ h with he|hc
  · apply headToSingle
    rw [he]; exact hl
  · exact headToSingle _ _ _ _ _ (principalTrans _ _ _ hc hl)

private def memberBoundCheck : PR 2 :=
  let t : PR 2 := .proj 0
  let p := one first (.proj 1)
  let q := one second (.proj 1)
  let yes := inc (.zero : PR 2)
  eqIf (one legalPR t) yes
    (eqIf (two comparePR t (one singletonPR q)) yes
      (eqIf (two principalMemberPR p t) yes (eqIf (two principalComparePR p q) yes yes .zero) yes) yes) yes

private theorem memberBoundExact (t p q : M) :
    at2 memberBoundCheck t (pairN p q)=Aperture.PRA.O ↔
      (at1 legalPR t=Aperture.PRA.O → at2 comparePR t (at1 singletonPR q)=Aperture.PRA.O →
       at2 principalMemberPR p t=Aperture.PRA.O → at2 principalComparePR p q=Aperture.PRA.O) := by
  unfold at2 memberBoundCheck
  simp only [eqIfE',twoE,oneE,fE,gE,Equations.proj,push0,push1,fstPair,sndPair,incE,Equations.zero]
  change (if at1 legalPR t=Aperture.PRA.O then
    (if at2 comparePR t (at1 singletonPR q)=Aperture.PRA.O then
      (if at2 principalMemberPR p t=Aperture.PRA.O then
        (if at2 principalComparePR p q=Aperture.PRA.O then Aperture.PRA.O else Z) else Aperture.PRA.O)
      else Aperture.PRA.O) else Aperture.PRA.O)=Aperture.PRA.O ↔ _
  split <;> rename_i h
  · split <;> rename_i k
    · split <;> rename_i m
      · split <;> rename_i e
        · exact iff_of_true rfl (fun _ _ _=>e)
        · exact iff_of_false (fun z=>Equations.nz _ z.symm) (fun z=>e (z h k m))
      · exact iff_of_true rfl (fun _ _ z=>False.elim (m z))
    · exact iff_of_true rfl (fun _ z=>False.elim (k z))
  · exact iff_of_true rfl (fun z=>False.elim (h z))

theorem memberBelowSingle (t p q : M) (h : at1 legalPR t=Aperture.PRA.O)
    (k : at2 comparePR t (at1 singletonPR q)=Aperture.PRA.O)
    (g : at2 principalMemberPR p t=Aperture.PRA.O) : at2 principalComparePR p q=Aperture.PRA.O := by
  apply (memberBoundExact t p q).mp _ h k g
  apply strongBool memberBoundCheck (pairN p q)
  intro x ih
  apply (memberBoundExact x p q).mpr
  intro h k g
  rcases splitNode x with rfl|⟨j,a,s,rfl⟩
  · rw [principalMemberZero] at g
    exact False.elim (Equations.nz _ g.symm)
  rw [singletonAny] at k
  rw [principalMemberNode] at g
  by_cases e : pairN j a=p
  · rw [← e]
    have hl := headBelowSingle _ _ _ _ _ k
    rw [decodePair] at hl
    exact hl
  · rw [ite_eq_right e] at g
    have ⟨_,hs,_⟩ := legalChildren _ _ _ (isOneNeZero h)
    have hl := legalTailBelowSingle _ _ _ _ _ h k
    rw [← singletonAny] at hl
    exact (memberBoundExact s p q).mp (ih s (nodeTailLT _ _ _)) ((legalBool _).resolve_left hs) hl g

#print axioms memberBelowSingle
#print axioms memberFirst
#print axioms memberLegal
#print axioms principalLex
#print axioms headBelowSingle
end ParameterFreeReaders.Buchholz.PRAModel
