import OrdinalAnalysisAdaptersOrbitPositionsTyped436.GeneratedPackageIndexChildren
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
namespace NativeLongAsk.IterativeCollapseTerms
open IterativeCollapseTypes OrderPotential OrderFormation OrderGradedTyping NativeLazyReceipt
open NativeQuery.NativeSelectedSemantics
open NativeLongAsk.ParametricPR.Typed (MaskRep CmpRep)

theorem rawChildTagTermOpen {g : Nat} {Δ : List Kind} {Γ : List Ty} (u : Tm g Δ Γ U) : (childTag u).term=rawChildTag u.term := rfl

theorem IndexPackage.after {g : Nat} {P : Nat→Nat} {R : Nat→Nat→Nat} {d : Decorated} {t u : Term}
    (h : Silent t u) (r : IndexPackage g P R d t) : IndexPackage g P R d u := by
  obtain ⟨m,hm,e,ht,hr⟩:=r
  exact ⟨m,hm,silentCancel h e (rawUPackValue m),ht,hr⟩

theorem rawChildIndexPrefix {u v b : Term} (h : Silent u v) : Silent (rawChildIndex u b) (rawChildIndex v b) :=
  silentAppL (silentSpec h J) _

variable {g : Nat} (valid : Tm g [] [] ValidTy) (before : Tm g [] [] BeforeTy)
variable (P : Nat→Nat) (R : Nat→Nat→Nat) (hp : MaskRep P valid.term) (hr : CmpRep R before.term)

theorem indexTelescope {Δ : List Kind} {Γ : List Ty}
    (v : Tm g Δ Γ ValidTy) (c : Tm g Δ Γ BeforeTy)
    (tag : Tm g Δ Γ CN) (root : Tm g Δ Γ J) (seed : Tm g Δ Γ L) (child : Tm g Δ Γ ChildTy)
    (as : List Ty) (xs ys : List Term) (h : as.length=xs.length) (ev : EvalFields xs ys)
    (P : Nat→Nat) (R : Nat→Nat→Nat) (d : Decorated) (ht : NumRep d.tag (tag.term.sub (env ys.reverse)))
    (hv : Value (tag.term.sub (env ys.reverse))) (hp : MaskRep P (v.term.sub (env ys.reverse)))
    (hr : CmpRep R (c.term.sub (env ys.reverse)))
    (rootRep : ValidLabels P d→JRep g d (root.term.sub (env ys.reverse)))
    (childRep : ValidLabels P d→∀ b e,LookupPath P R d b e→b≠d.tag→∀ k,NumRep b k→
      JRep g e (rawChildIndex (.app (child.term.sub (env ys.reverse)) k) k)) :
    IndexPackage g P R d (apps (lams as (nodePackage v c tag root seed child).term) xs) :=
  IndexPackage.prefix (telescopePending as xs ys _ h ev) (nodeIndexPackageSub v c tag root seed child _ P R d ht hv hp hr rootRep childRep)

include hp hr

theorem generatedLeafIndex (a : Nat) (k : Term) (hk : NumRep a k) :
    IndexPackage g P R (.leaf a) (.app (generatedLeafHandler valid before).term k) := by
  obtain ⟨v,e,hv⟩:=hk
  unfold generatedLeafHandler
  change IndexPackage g P R (.leaf a) (apps (lams [CN] _) [k])
  refine indexTelescope _ _ _ _ _ _ _ _ _ rfl (.cons e hv.1 .nil) P R (.leaf a) ⟨v,.refl _,hv⟩ hv.1 ?_ ?_ ?_ ?_
  · simpa only [Tm.weak,Tm.rename,termSubRen,closedTmSub] using hp
  · simpa only [Tm.weak,Tm.rename,termSubRen,closedTmSub] using hr
  · intro _
    rw [rawJLeafTerm,rawJLeafSub]
    exact JRep.rawLeaf v ⟨v,.refl _,hv⟩
  · intro _ b e h hn k hk
    cases h with
    | root=>exact False.elim (hn rfl)

theorem generatedSuccIndex (a : Nat) (d : Decorated) (k r : Term) (hk : NumRep a k) (hchild : IndexPackage g P R d r) :
    IndexPackage g P R (.succ a d) (.app (.app (generatedSuccHandler valid before).term k) r) := by
  obtain ⟨v,e,hv⟩:=hk
  obtain ⟨w,we,wv,wr⟩:=hchild.normal
  unfold generatedSuccHandler
  change IndexPackage g P R (.succ a d) (apps (lams [CN,U] _) [k,r])
  refine indexTelescope _ _ _ _ _ _ _ _ _ rfl (.cons e hv.1 (.cons we wv .nil)) P R (.succ a d) ⟨v,.refl _,hv⟩ hv.1 ?_ ?_ ?_ ?_
  · rw [closedWeakenPrefixSub]; exact hp
  · rw [closedWeakenPrefixSub]; exact hr
  · intro hvalid
    rw [rawJSuccTerm,rawJSuccSub,rawChildIndexTerm,rawChildIndexSub,rawChildTagTermOpen,rawChildTagSub]
    exact JRep.rawSucc v _ ⟨v,.refl _,hv⟩ (wr.readRoot hvalid.2)
  · intro hvalid b q h hn u hu
    cases h with
    | root=>exact False.elim (hn rfl)
    | succ hc hn' h=>
      obtain ⟨x,xe,xv⟩:=hu
      have ee : Silent (.app (.lam CN (w.ren (·+1))) u) w := by
        refine silentTrans (silentAppR xe (.lam _ _)) ?_
        have e:=silentBeta CN (w.ren (·+1)) xv.1
        rw [plugLift] at e
        exact e
      have h' : JRep g q (rawChildIndex w u) := wr.read hvalid.2 _ _ h u ⟨x,xe,xv⟩
      exact JRep.prefix (rawChildIndexPrefix ee) h'


#print axioms generatedSuccIndex
end NativeLongAsk.IterativeCollapseTerms
