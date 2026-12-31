import OrdinalAnalysisAdaptersBuchholzPRA436.ComparatorRecursion

/-! The entire strict transitivity argument for the conventional
recursive numerical comparator, valid in arbitrary PRA models.
Strong induction is the existing Boolean-scan principle derived from
quantifier-free induction. -/
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.PRAModel
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open scoped Aperture.PRA.Packed
attribute [local instance] Classical.propDecidable
variable {M : Type} [Ops M] [Model M]

omit [Ops M] [Model M] in
private theorem push0 {n : Nat} (x : M) (v : Fin n→M) : push x v 0=x := rfl
private def reflexiveZero : PR 1 :=
  eqIf (two comparePR (.proj 0) (.proj 0)) .zero (inc .zero) .zero

private theorem reflExact (a : M) :
    at1 reflexiveZero a=Aperture.PRA.O ↔ at2 comparePR a a=Z := by
  unfold at1 reflexiveZero
  rw [eqIfE']
  simp only [twoE,Equations.proj,push0,Equations.zero,incE]
  change (if at2 comparePR a a=Z then Aperture.PRA.O else Z)=Aperture.PRA.O ↔ _
  by_cases h : at2 comparePR a a=Z
  · simp [h]
  · simp [h]
    exact fun h0=>Equations.nz _ h0.symm

theorem cmpIrrefl (a : M) : at2 comparePR a a=Z := by
  apply (reflExact a).mp
  apply strongBool1
  intro x ih
  apply (reflExact x).mpr
  rcases splitNode x with rfl|⟨i,a,t,rfl⟩
  · exact cmpZeroZero
  · rw [cmpSameTail]
    exact (reflExact t).mp (ih t (nodeTailLT _ _ _))

def tripleN (a b c : M) := pairN a (pairN b c)

theorem tripleStrict {a b c d e f : M}
    (ha : a<ₚ d) (hb : b<ₚ e) (hc : c<ₚ f) : tripleN a b c<ₚ tripleN d e f :=
  pairStrict ha (pairStrict hb hc)

private def transCheck : PR 1 :=
  let a : PR 1 := first
  let b := one first second
  let c := one second second
  let ab := two comparePR a b
  let bc := two comparePR b c
  let ac := two comparePR a c
  let yes := inc (.zero : PR 1)
  eqIf ab yes (eqIf bc yes (eqIf ac yes yes .zero) yes) yes

private theorem transExact (w : M) :
    at1 transCheck w=Aperture.PRA.O ↔
      (at2 comparePR (Packed.F w) (Packed.F (Packed.G w))=Aperture.PRA.O →
       at2 comparePR (Packed.F (Packed.G w)) (Packed.G (Packed.G w))=Aperture.PRA.O →
       at2 comparePR (Packed.F w) (Packed.G (Packed.G w))=Aperture.PRA.O) := by
  unfold at1 transCheck
  rw [eqIfE',eqIfE',eqIfE']
  simp only [twoE,oneE,fE,gE,incE,Equations.zero]
  change (if at2 comparePR (Packed.F w) (Packed.F (Packed.G w))=Aperture.PRA.O then
    (if at2 comparePR (Packed.F (Packed.G w)) (Packed.G (Packed.G w))=Aperture.PRA.O then
      (if at2 comparePR (Packed.F w) (Packed.G (Packed.G w))=Aperture.PRA.O then Aperture.PRA.O else Z)
      else Aperture.PRA.O) else Aperture.PRA.O)=Aperture.PRA.O ↔ _
  split <;> rename_i h₁
  · split <;> rename_i h₂
    · split <;> rename_i h₃
      · simp [h₁,h₂,h₃]
      · simp [h₁,h₂,h₃]
        exact fun h0=>Equations.nz _ h0.symm
    · simp [h₁,h₂]
  · simp [h₁]

private theorem cmpZeroRight (x : M) : at2 comparePR x Z=Z := by
  rcases splitNode x with rfl|⟨i,a,t,rfl⟩
  · exact cmpZeroZero
  · exact cmpNodeZero _ _ _

private theorem cmpZeroLeft (x : M) (h : x≠Z) : at2 comparePR Z x=Aperture.PRA.O := by
  rcases splitNode x with rfl|⟨i,a,t,rfl⟩
  · contradiction
  · exact cmpZeroNode _ _ _

private theorem ltLe (a b : M) (h : a<ₚ b) : a≤ₚ b :=
  leTrans (leStep _) h

private theorem cmpIndexLe (i j a b t u : M)
    (h : at2 comparePR (node i a t) (node j b u)=Aperture.PRA.O) : i≤ₚ j := by
  rcases leOrLt i j with h|hgt
  · exact h
  · rw [compareHeadGT _ _ _ _ _ _ hgt] at h
    exact False.elim (Equations.nz _ h.symm)

/-- The actual comparator is transitive in every arbitrary PRA model,
not just on standard finite syntax trees. -/
theorem cmpTransitive (a b c : M)
    (h₁ : at2 comparePR a b=Aperture.PRA.O) (h₂ : at2 comparePR b c=Aperture.PRA.O) :
    at2 comparePR a c=Aperture.PRA.O := by
  have all : ∀ w : M,at1 transCheck w=Aperture.PRA.O := by
    apply strongBool1
    intro w ih
    apply (transExact w).mpr
    let a := Packed.F w
    let b := Packed.F (Packed.G w)
    let c := Packed.G (Packed.G w)
    have hw : tripleN a b c=w := by unfold tripleN a b c; rw [decodePair,decodePair]
    change at2 comparePR a b=Aperture.PRA.O →
      at2 comparePR b c=Aperture.PRA.O → at2 comparePR a c=Aperture.PRA.O
    intro ab bc
    have ih3 (x y z : M) (ha : x<ₚ a) (hb : y<ₚ b) (hc : z<ₚ c)
        (hxy : at2 comparePR x y=Aperture.PRA.O) (hyz : at2 comparePR y z=Aperture.PRA.O) :
        at2 comparePR x z=Aperture.PRA.O := by
      have h := tripleStrict ha hb hc
      rw [hw] at h
      have hh := (transExact (tripleN x y z)).mp (ih _ h)
      simp only [tripleN,fstPair,sndPair] at hh
      exact hh hxy hyz
    have bne : b≠Z := by intro h; rw [h,cmpZeroRight] at ab; exact Equations.nz _ ab.symm
    have cne : c≠Z := by intro h; rw [h,cmpZeroRight] at bc; exact Equations.nz _ bc.symm
    rcases splitNode a with ha|⟨i,a₀,t,ha⟩
    · rw [ha]; exact cmpZeroLeft c cne
    rcases splitNode b with hb|⟨j,b₀,u,hb⟩
    · contradiction
    rcases splitNode c with hc|⟨k,c₀,v,hc⟩
    · contradiction
    have habe := ha ▸ hb ▸ ab
    have hbce := hb ▸ hc ▸ bc
    have hij := cmpIndexLe _ _ _ _ _ _ habe
    have hjk := cmpIndexLe _ _ _ _ _ _ hbce
    rcases ltOrEq hij with hij'|eij
    · rw [ha,hc]
      exact compareHeadLT _ _ _ _ _ _ (leTrans hij' hjk)
    rcases ltOrEq hjk with hjk'|ejk
    · rw [ha,hc]
      have h : i<ₚ k := eij.symm ▸ hjk'
      exact compareHeadLT _ _ _ _ _ _ h
    subst j
    subst k
    rw [ha,hc]
    by_cases abEq : a₀=b₀
    · subst b₀
      rw [cmpSameTail] at habe
      by_cases bcEq : a₀=c₀
      · subst c₀
        rw [cmpSameTail] at hbce ⊢
        exact ih3 t u v (ha.symm ▸ nodeTailLT _ _ _) (hb.symm ▸ nodeTailLT _ _ _)
          (hc.symm ▸ nodeTailLT _ _ _) habe hbce
      · rw [cmpSameArg _ _ _ _ _ bcEq] at hbce ⊢
        exact hbce
    · rw [cmpSameArg _ _ _ _ _ abEq] at habe
      by_cases bcEq : b₀=c₀
      · subst c₀
        rw [cmpSameArg _ _ _ _ _ abEq]
        exact habe
      · rw [cmpSameArg _ _ _ _ _ bcEq] at hbce
        have h := ih3 a₀ b₀ c₀ (ha.symm ▸ nodeArgLT _ _ _) (hb.symm ▸ nodeArgLT _ _ _)
          (hc.symm ▸ nodeArgLT _ _ _) habe hbce
        have acNe : a₀≠c₀ := by
          intro he; rw [← he,cmpIrrefl] at h; exact Equations.nz _ h.symm
        rw [cmpSameArg _ _ _ _ _ acNe]
        exact h
  have h := (transExact (tripleN a b c)).mp (all _)
  simp only [tripleN,fstPair,sndPair] at h
  exact h h₁ h₂

#print axioms cmpIrrefl
#print axioms cmpTransitive
end ParameterFreeReaders.Buchholz.PRAModel
