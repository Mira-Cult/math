import OrdinalAnalysisAdaptersBuchholzPRA436.SectorModel

/-! The actual lexicographic prefix decomposition witness programs,
justified in arbitrary PRA models by paired numerical descent. -/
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

private def decompCheck : PR 2 :=
  let u := one first (.proj 0)
  let z := one second (.proj 0)
  let p : PR 2 := .proj 1
  let v := two termDropPR (one termLengthPR u) z
  let b := one principalHeadPR v
  let yes := inc (.zero : PR 2)
  eqIf (two comparePR z (two appendOnePR u p)) yes
    (eqIf (two comparePR z u) yes yes
      (eqIf z u yes (chooseZero v .zero
        (eqIf (two termAppendPR u v) z (eqIf (two principalComparePR b p) yes yes .zero) .zero)))) yes

private theorem decompExact (u z p : M) :
    at2 decompCheck (pairN u z) p=Aperture.PRA.O ↔
      (at2 comparePR z (at2 appendOnePR u p)=Aperture.PRA.O →
       at2 comparePR z u≠Aperture.PRA.O → z≠u →
       let v := at2 termDropPR (at1 termLengthPR u) z
       v≠Z ∧ at2 termAppendPR u v=z ∧
       at2 principalComparePR (at1 principalHeadPR v) p=Aperture.PRA.O) := by
  unfold at2 decompCheck
  simp only [eqIfE',chooseE,twoE,oneE,fE,gE,Equations.proj,push0,push1,fstPair,sndPair,incE,Equations.zero]
  let v := at2 termDropPR (at1 termLengthPR u) z
  change (if at2 comparePR z (at2 appendOnePR u p)=Aperture.PRA.O then
    (if at2 comparePR z u=Aperture.PRA.O then Aperture.PRA.O else if z=u then Aperture.PRA.O else
      cond v Z (if at2 termAppendPR u v=z then
        if at2 principalComparePR (at1 principalHeadPR v) p=Aperture.PRA.O then Aperture.PRA.O else Z else Z))
    else Aperture.PRA.O)=Aperture.PRA.O ↔
      (at2 comparePR z (at2 appendOnePR u p)=Aperture.PRA.O →
       at2 comparePR z u≠Aperture.PRA.O → z≠u →
       v≠Z ∧ at2 termAppendPR u v=z ∧ at2 principalComparePR (at1 principalHeadPR v) p=Aperture.PRA.O)
  split <;> rename_i h
  · split <;> rename_i k
    · exact iff_of_true rfl (fun _ e=>False.elim (e k))
    · split <;> rename_i e
      · exact iff_of_true rfl (fun _ _ n=>False.elim (n e))
      · by_cases hv : v=Z
        · rw [hv,condZ]
          exact iff_of_false (fun h=>Equations.nz _ h.symm) (fun a=>(a h k e).1 rfl)
        · rw [condNZ hv]
          split <;> rename_i ha
          · split <;> rename_i hb
            · exact iff_of_true rfl (fun _ _ _=>⟨hv,ha,hb⟩)
            · exact iff_of_false (fun h=>Equations.nz _ h.symm) (fun a=>hb (a h k e).2.2)
          · exact iff_of_false (fun h=>Equations.nz _ h.symm) (fun a=>ha (a h k e).2.1)
  · exact iff_of_true rfl (fun a=>False.elim (h a))

theorem decomposeSuffixM (u z p : M)
    (h : at2 comparePR z (at2 appendOnePR u p)=Aperture.PRA.O)
    (k : at2 comparePR z u≠Aperture.PRA.O) (e : z≠u) :
    let v := at2 termDropPR (at1 termLengthPR u) z
    v≠Z ∧ at2 termAppendPR u v=z ∧
      at2 principalComparePR (at1 principalHeadPR v) p=Aperture.PRA.O := by
  have all : ∀ w : M, at2 decompCheck w p=Aperture.PRA.O := by
    apply strongBool decompCheck p
    intro w ih
    let u := Packed.F w
    let z := Packed.G w
    have he : pairN u z=w := decodePair _
    rw [←he]
    apply (decompExact u z p).mpr
    intro h k e
    rcases splitNode u with hu|⟨i,a,t,hu⟩
    · rw [hu,appendOneValue,termAppendZeroLeft,singletonAny] at h
      rw [hu] at e
      rw [hu,termLengthZero,termDropZero]
      dsimp only
      rw [termAppendZeroLeft]
      refine ⟨e,rfl,?_⟩
      rcases splitNode z with hz|⟨j,b,s,hz⟩
      · exact False.elim (e hz)
      · rw [hz,principalHeadNode]
        rw [hz] at h
        have hl := headBelowSingle _ _ _ _ _ h
        rw [decodePair] at hl
        exact hl
    rcases splitNode z with hz|⟨j,b,s,hz⟩
    · rw [hu,hz,cmpZeroNode] at k
      exact False.elim (k rfl)
    rw [hu,hz,appendOneValue,termAppendNode] at h
    rw [hu,hz] at k
    have hji : j=i := by
      rcases leOrLt j i with hy|hy
      · rcases ltOrEq hy with l|r
        · rw [compareHeadLT _ _ _ _ _ _ l] at k
          exact False.elim (k rfl)
        · exact r
      · rw [compareHeadGT _ _ _ _ _ _ hy] at h
        exact False.elim (Equations.nz _ h.symm)
    subst j
    have hba : b=a := by
      by_cases eb : b=a
      · exact eb
      · rw [cmpSameArg _ _ _ _ _ eb] at h k
        exact False.elim (k h)
    subst b
    rw [cmpSameTail,←appendOneValue] at h
    rw [cmpSameTail] at k
    have es : s≠t := by
      intro ee
      subst s
      exact e (hz.trans hu.symm)
    have hb := pairStrict (hu.symm ▸ nodeTailLT i a t) (hz.symm ▸ nodeTailLT i a s)
    rw [he] at hb
    have ⟨hv,ha,hl⟩ := (decompExact t s p).mp (ih _ hb) h k es
    rw [hu,hz,suffixNode]
    dsimp only
    rw [termAppendNode,ha]
    exact ⟨hv,rfl,hl⟩
  exact (decompExact u z p).mp (all _) h k e

theorem decomposeHeadValue (u z : M) :
    at2 decomposeHeadPR u z=at1 principalHeadPR (at2 termDropPR (at1 termLengthPR u) z) := by
  unfold at2 decomposeHeadPR
  rw [oneE,twoE,oneE,Equations.proj,Equations.proj]
  rfl

theorem decomposeTailValue (u z : M) :
    at2 decomposeTailPR u z=at2 termDropPR (S (at1 termLengthPR u)) z := by
  unfold at2 decomposeTailPR
  rw [twoE,incE,oneE,Equations.proj,Equations.proj]
  rfl

theorem termDropAfterOne (n z : M) :
    at2 termDropPR (S n) z=at2 termDropPR Aperture.PRA.O (at2 termDropPR n z) := by
  apply lettersInjective
  rw [termDropModel,termDropModel,termDropModel,dropS]
  change _=drop (S Z) (drop n (at1 lettersPR z))
  rw [dropS,dropZ]

theorem decomposePrefixM (u z p : M)
    (h : at2 comparePR z (at2 appendOnePR u p)=Aperture.PRA.O)
    (k : at2 comparePR z u≠Aperture.PRA.O) (e : z≠u) :
    at2 principalComparePR (at2 decomposeHeadPR u z) p=Aperture.PRA.O ∧
      at3 prefixExtensionPR u (at2 decomposeHeadPR u z) (at2 decomposeTailPR u z)=z := by
  have ⟨hv,ha,hlt⟩ := decomposeSuffixM u z p h k e
  rw [decomposeHeadValue,decomposeTailValue,termDropAfterOne]
  let v := at2 termDropPR (at1 termLengthPR u) z
  change at2 principalComparePR (at1 principalHeadPR v) p=Aperture.PRA.O ∧
    at3 prefixExtensionPR u (at1 principalHeadPR v) (at2 termDropPR Aperture.PRA.O v)=z
  change v≠Z at hv
  change at2 termAppendPR u v=z at ha
  refine ⟨hlt,?_⟩
  rcases splitNode v with hz|⟨j,b,s,hz⟩
  · exact False.elim (hv hz)
  rw [hz,principalHeadNode,termDropOneNode,prefixExtensionValue,singletonAppend,fstPair,sndPair]
  rw [hz] at ha
  exact ha

#print axioms decomposePrefixM
end ParameterFreeReaders.Buchholz.PRAModel
