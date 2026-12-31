import FiniteOrderCollapsing.PRA.LazyPRAModelCost
set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace FiniteTrace.LazyNumeric
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
attribute [local instance] Classical.propDecidable
noncomputable section
variable {M : Type} [Ops M] [Model M]

theorem oneNoChildM (i r : M) : nextM (nodeM 0 []) i r=Z := by
  rw [nextE]
  simp only [fieldNodeListM,List.getElem?_cons_zero,Option.getD_some,selectM,eq_self,ite_true]

theorem evalLeafNoChildM (e env i r : M) (h : fieldM 0 e≠lit 2) :
    nextM (nodeM 2 [e,env]) i r=Z := by
  rw [nextE]
  simp only [fieldNodeListM,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,
    selectM,litEqIff,show 2≠0 by decide,show 2≠1 by decide,eq_self,ite_true,ite_false,appChildE,h]
  split <;> rfl

theorem rootChildCasesM {e i r d : M} (h : nextM (rootCostM e) i r=S d) :
    d=nodeM 0 [] ∨ d=nodeM 2 [e,Z] := by
  rw [nextE] at h
  simp only [rootCostM,fieldNodeListM,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,
    selectM,litEqIff,Nat.one_ne_zero,eq_self,ite_true,ite_false] at h
  split at h
  · split at h
    · exact Or.inl (Equations.inj _ _ h).symm
    · split at h
      · exact Or.inr (Equations.inj _ _ h).symm
      · exact False.elim (Equations.nz _ h.symm)
  · exact False.elim (Equations.nz _ h.symm)

theorem evalAppChildCasesM {f x env i r d : M} (h : nextM (nodeM 2 [nodeM 2 [f,x],env]) i r=S d) :
    d=nodeM 0 [] ∨ d=nodeM 3 [nodeM 1 [f,env],nodeM 1 [x,env]] ∨
      d=nodeM 2 [x,env] ∨ d=nodeM 2 [f,env] := by
  rw [nextE] at h
  simp only [fieldNodeListM,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,
    selectM,litEqIff,show 2≠0 by decide,show 2≠1 by decide,eq_self,ite_true,ite_false,appChildE] at h
  split at h
  · split at h
    · exact Or.inr (Or.inl (Equations.inj _ _ h).symm)
    · split at h
      · exact Or.inl (Equations.inj _ _ h).symm
      · split at h
        · exact Or.inr (Or.inr (Or.inl (Equations.inj _ _ h).symm))
        · split at h
          · exact Or.inl (Equations.inj _ _ h).symm
          · split at h
            · exact Or.inr (Or.inr (Or.inr (Equations.inj _ _ h).symm))
            · split at h
              · exact Or.inl (Equations.inj _ _ h).symm
              · exact False.elim (Equations.nz _ h.symm)
  · exact False.elim (Equations.nz _ h.symm)

theorem familyChildCasesM {f x i r d : M} (h : nextM (nodeM 4 [f,x]) i r=S d) :
    d=nodeM 3 [nodeM 5 [f,i],nodeM 0 [x]] := by
  rw [nextE] at h
  simp only [fieldNodeListM,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,
    selectM,litEqIff,show 4≠0 by decide,show 4≠1 by decide,show 4≠2 by decide,show 4≠3 by decide,eq_self,ite_true,ite_false] at h
  split at h
  · exact (Equations.inj _ _ h).symm
  · exact False.elim (Equations.nz _ h.symm)

theorem callChildCasesM {fd xd f x rf rx i r d : M}
    (hf : verifyM rf fd=S f) (hx : verifyM rx xd=S x)
    (h : nextM (nodeM 3 [fd,xd]) i r=S d) :
    callChildM f x i=S d := by
  rw [nextE] at h
  simp only [fieldNodeListM,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,
    selectM,litEqIff,show 3≠0 by decide,show 3≠1 by decide,show 3≠2 by decide,eq_self,ite_true,ite_false] at h
  split at h
  · exact False.elim (Equations.nz _ h.symm)
  · rename_i hf0
    split at h
    · exact False.elim (Equations.nz _ h.symm)
    · rename_i hx0
      have hfv := (pos hf0).symm
      have hxv := (pos hx0).symm
      obtain ⟨_,he⟩:=verifyUniqueM hfv hf
      obtain ⟨_,he'⟩:=verifyUniqueM hxv hx
      rwa [he,he'] at h

/-- Known first-halting head receipts produce exactly the same
call-child value as the raw checker, with the actual receipt code. -/
theorem nextCallKnownM {fd xd f x rf rx i : M}
    (hf : verifyM rf fd=S f) (hx : verifyM rx xd=S x) :
    nextM (nodeM 3 [fd,xd]) i (nodeM 0 [rf,rx])=callChildM f x i := by
  rw [nextE]
  simp only [fieldNodeListM,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,
    selectM,litEqIff,show 3≠0 by decide,show 3≠1 by decide,show 3≠2 by decide,eq_self,ite_true,ite_false,
    hf,hx,Equations.nz,predS]

theorem callClosureCasesM {b env x i d : M}
    (h : callChildM (nodeM 0 [b,env]) x i=S d) :
    d=nodeM 2 [b,consN x env] ∨ d=nodeM 0 [] := by
  rw [callChildE] at h
  simp only [fieldNodeListM,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,
    selectM,eq_self,ite_true] at h
  split at h
  · exact Or.inl (Equations.inj _ _ h).symm
  · split at h
    · exact Or.inr (Equations.inj _ _ h).symm
    · exact False.elim (Equations.nz _ h.symm)

theorem callNumNoChildM (n x i : M) : callChildM (nodeM 1 [n]) x i=Z := by
  rw [callChildE]
  simp only [fieldNodeListM,List.getElem?_cons_zero,Option.getD_some,selectM,litEqIff,Nat.one_ne_zero,eq_self,ite_true,ite_false]

theorem callJoinCasesM {f x i d : M} (h : callChildM (nodeM 3 [f]) x i=S d) :
    d=nodeM 4 [f,x] ∨ d=nodeM 0 [] := by
  rw [callChildE] at h
  simp only [fieldNodeListM,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,
    selectM,litEqIff,show 3≠0 by decide,show 3≠1 by decide,show 3≠2 by decide,eq_self,ite_true,ite_false] at h
  split at h
  · exact Or.inl (Equations.inj _ _ h).symm
  · split at h
    · exact Or.inr (Equations.inj _ _ h).symm
    · exact False.elim (Equations.nz _ h.symm)

theorem allNumeralsReceiptM (n : M) :
    verifyM O (nodeM 5 [nodeM 0 [],n])=S (nodeM 1 [n]) := by
  apply prependReceiptM ?_ (headReceiptM _)
  rw [optState,whModelE]
  simp only [fieldNodeListM,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,selectM,litEqIff,
    show 5≠0 by decide,show 5≠1 by decide,show 5≠2 by decide,show 5≠3 by decide,show 5≠4 by decide,
    ite_false,ite_true,eq_self,memberRuleM]


#print axioms rootChildCasesM
#print axioms evalAppChildCasesM
#print axioms callChildCasesM
end
end FiniteTrace.LazyNumeric
