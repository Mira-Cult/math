import OrdinalAnalysisAdaptersBuchholzPi11Proof436.HistoryWordModel
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2000000
namespace Aperture.PRA.ParameterFreeHistoryModel
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows Aperture.PRA.ParameterFreePathModel
open scoped Aperture.PRA.Packed
attribute [local instance] Classical.propDecidable
variable {M : Type} [Ops M] [Model M]

theorem appendCommon (p a b : M) : kbM (appendM p a) (appendM p b)=kbM a b := by
  let n := width p
  have h : ∀ i, i≤ₚ n →
      kbM (appendM (drop (n⊖ₚ i) p) a) (appendM (drop (n⊖ₚ i) p) b)=kbM a b := by
    refine Model.induction _ (by unfold n appendM kbM drop;pra_matrix) ?_ ?_
    · intro _;rw [subZ,show n=width p from rfl,widthEnd,appendNilM,appendNilM]
    · intro i ih h
      let j := n⊖ₚ S i
      have hn : drop j p≠Z := bounds.mp (reflectLt h)
      have he := consDecode hn
      change kbM (appendM (drop j p) a) (appendM (drop j p) b)=_
      rw [←he,appendConsM,appendConsM,kbConsEq,←dropS]
      exact (by simpa only [j,ltDiff h] using ih (leTrans (leStep _) h))
  have he := h n (leR n)
  rw [subSelf,dropZ] at he
  exact he

theorem appendRightNil (p : M) : appendM p Z=p := by
  apply sameRows
  · rw [appendWidthM,widthNil,addZ]
  · intro i h;rw [appendSlotL (by rwa [appendWidthM,widthNil,addZ] at h)]

theorem dropAppend (l r : M) : drop (width l) (appendM l r)=r := by
  rw [appendEqM]
  have hw : width (scanAccM (width l) l Z)=width l := by
    rw [scanWidthM l Z _ (leR _),widthNil,addZ]
  rw [scanAfterM (by rw [hw];exact leR _) (leR _),subSelf,scanZeroM]

theorem appendAssoc (a b c : M) : appendM (appendM a b) c=appendM a (appendM b c) := by
  let n := width a
  have h : ∀ i, i≤ₚ n → appendM (appendM (drop (n⊖ₚ i) a) b) c=appendM (drop (n⊖ₚ i) a) (appendM b c) := by
    refine Model.induction _ (by unfold n appendM drop;pra_matrix) ?_ ?_
    · intro _;rw [subZ,show n=width a from rfl,widthEnd,appendNilM,appendNilM]
    · intro i ih h
      let k:=n⊖ₚ S i
      have hk:drop k a≠Z := bounds.mp (reflectLt h)
      have he:=consDecode hk
      change appendM (appendM (drop k a) b) c=appendM (drop k a) (appendM b c)
      rw [←he,appendConsM,appendConsM,appendConsM,←dropS]
      exact congrArg (consN (head (drop k a))) (by simpa only [k,ltDiff h] using ih (leTrans (leStep _) h))
  have h' := h n (leR n)
  rw [subSelf,dropZ] at h'
  exact h'

theorem kbProperPrefix (p a : M) (ha:a≠Z) : kbM (appendM p a) p=S Z := by
  calc
    kbM (appendM p a) p = kbM (appendM p a) (appendM p Z) := congrArg (kbM (appendM p a)) (appendRightNil p).symm
    _ = kbM a Z := appendCommon _ _ _
    _ = S Z := kbNilR _ ha

theorem kbPrefixLt (p a b l r : M) (h:a<ₚ b) :
    kbM (appendM p (consN a l)) (appendM p (consN b r))=S Z := by rw [appendCommon,kbConsLt _ _ _ _ h]

theorem kbTransStep (a b c : M)
    (ih : kbM (tail a) (tail b)=S Z → kbM (tail b) (tail c)=S Z → kbM (tail a) (tail c)=S Z)
    (hab:kbM a b=S Z) (hbc:kbM b c=S Z) : kbM a c=S Z := by
  rcases splitWord a with ha|⟨x,l,ha⟩
  · rw [ha,kbNilL] at hab; exact False.elim (Equations.nz _ hab.symm)
  · rcases splitWord b with hb|⟨y,r,hb⟩
    · rw [hb,kbNilL] at hbc; exact False.elim (Equations.nz _ hbc.symm)
    · rcases splitWord c with hc|⟨z,s,hc⟩
      · rw [hc,ha];exact kbNilR _ (show consN x l≠Z from Equations.nz _)
      · rw [ha,hb] at hab;rw [hb,hc] at hbc
        have hxy : x≤ₚ y := by
          rcases leOrLt x y with h|h
          · exact h
          · rw [kbConsGt _ _ _ _ h] at hab;exact False.elim (Equations.nz _ hab.symm)
        have hyz : y≤ₚ z := by
          rcases leOrLt y z with h|h
          · exact h
          · rw [kbConsGt _ _ _ _ h] at hbc;exact False.elim (Equations.nz _ hbc.symm)
        rw [ha,hc]
        rcases ltOrEq hxy with h|h
        · exact kbConsLt _ _ _ _ (leTrans h hyz)
        · subst y
          rcases ltOrEq hyz with h|h
          · exact kbConsLt _ _ _ _ h
          · subst z
            rw [kbConsEq] at hab hbc ⊢
            rw [ha,hb,hc,tailCons,tailCons,tailCons] at ih
            exact ih hab hbc

theorem kbTrans (a b c : M) (hab:kbM a b=S Z) (hbc:kbM b c=S Z) : kbM a c=S Z := by
  let n := (a⊕ₚ b)⊕ₚ c
  have ha : a≤ₚ n := leTrans (leParts _ _) (leParts _ _)
  have hb : b≤ₚ n := leTrans (leParts' _ _) (leParts _ _)
  have hc : c≤ₚ n := leParts' _ _
  have aux : ∀ i, kbM (drop (n⊖ₚ i) a) (drop (n⊖ₚ i) b)=S Z →
      kbM (drop (n⊖ₚ i) b) (drop (n⊖ₚ i) c)=S Z → kbM (drop (n⊖ₚ i) a) (drop (n⊖ₚ i) c)=S Z := by
    refine Model.induction _ (by unfold n kbM drop;pra_matrix) ?_ ?_
    · rw [subZ,stopped (selfNil a) ha,stopped (selfNil b) hb,kbNilL]
      intro h;exact False.elim (Equations.nz _ h.symm)
    · intro i ih
      rw [subS]
      by_cases z : n⊖ₚ i=Z
      · rw [z,predZ];rw [z] at ih;exact ih
      · let k := P (n⊖ₚ i)
        have hk : S k=n⊖ₚ i := pos z
        change kbM (drop k a) (drop k b)=S Z → kbM (drop k b) (drop k c)=S Z → _
        apply kbTransStep
        rw [←dropS,←dropS,←dropS,hk]
        exact ih
  have h := aux n
  rw [subSelf,dropZ,dropZ,dropZ] at h
  exact h hab hbc

theorem kbIrrefl (a : M) : kbM a a=Z := by
  have aux : ∀ i, kbM (drop (a⊖ₚ i) a) (drop (a⊖ₚ i) a)=Z := by
    refine Model.induction _ (by unfold kbM drop;pra_matrix) ?_ ?_
    · rw [subZ,selfNil,kbNilL]
    · intro i ih
      rw [subS]
      by_cases z:a⊖ₚ i=Z
      · rw [z,predZ];rw [z] at ih;exact ih
      · let k:=P (a⊖ₚ i)
        have hk:S k=a⊖ₚ i:=pos z
        change kbM (drop k a) (drop k a)=Z
        rcases splitWord (drop k a) with he|⟨x,w,he⟩
        · rw [he,kbNilL]
        · rw [he,kbConsEq]
          have hw : drop (a⊖ₚ i) a=w := by rw [←hk,dropS,he,tailCons]
          rwa [hw] at ih
  simpa only [subSelf,dropZ] using aux a

#print axioms appendCommon
#print axioms appendAssoc
#print axioms dropAppend
#print axioms kbTrans
#print axioms kbIrrefl
end Aperture.PRA.ParameterFreeHistoryModel
