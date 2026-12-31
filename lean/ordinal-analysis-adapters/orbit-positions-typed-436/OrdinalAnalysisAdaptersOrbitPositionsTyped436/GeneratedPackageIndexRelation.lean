import OrdinalAnalysisAdaptersOrbitPositionsTyped436.GeneratedPackageNodeIndex
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
namespace NativeLongAsk.IterativeCollapseTerms
open IterativeCollapseTypes OrderPotential OrderFormation OrderGradedTyping NativeLazyReceipt
open NativeQuery.NativeSelectedSemantics
open NativeLongAsk.ParametricPR.Typed (MaskRep CmpRep)

def ValidLabels (P : Nat→Nat) : Decorated→Prop
  | .leaf a=>P a≠0
  | .succ a d=>P a≠0 ∧ ValidLabels P d
  | .limit a _ f=>P a≠0 ∧ ∀ n,ValidLabels P (f n)

theorem ValidLabels.root {P : Nat→Nat} {d : Decorated} (h : ValidLabels P d) : P d.tag≠0 := by cases d <;> first | exact h | exact h.1

/-- An actual lookup follows only the selected child of the decorated
index at each smaller root. The relation does not enumerate all trees
or assume a readback of any arbitrary unadmitted coordinate. -/
inductive LookupPath (P : Nat→Nat) (R : Nat→Nat→Nat) : Decorated→Nat→Decorated→Prop
  | root (d : Decorated) (h : P d.tag≠0) : LookupPath P R d d.tag d
  | succ {a b : Nat} {d e : Decorated} (hc : containsValue P R a b≠0) (hn : b≠a)
      (h : LookupPath P R d b e) : LookupPath P R (.succ a d) b e
  | limit {a b : Nat} {k : Nat→Nat} {f : Nat→Decorated} {e : Decorated}
      (hc : containsValue P R a b≠0) (hn : b≠a) (h : LookupPath P R (f (k b)) b e) : LookupPath P R (.limit a k f) b e

theorem LookupPath.contains {P : Nat→Nat} {R : Nat→Nat→Nat} {d e : Decorated} {b : Nat}
    (h : LookupPath P R d b e) : containsValue P R d.tag b≠0 := by
  cases h with
  | root d h=>simp [containsValue,h]
  | succ hc hn h=>exact hc
  | limit hc hn h=>exact hc

theorem LookupPath.atRoot {P : Nat→Nat} {R : Nat→Nat→Nat} {d e : Decorated} {b : Nat}
    (h : LookupPath P R d b e) (he : b=d.tag) : e=d := by
  cases h with
  | root=>rfl
  | succ hc hn h=>exact False.elim (hn he)
  | limit hc hn h=>exact False.elim (hn he)

def IndexPackage (g : Nat) (P : Nat→Nat) (R : Nat→Nat→Nat) (d : Decorated) (t : Term) : Prop :=
  ∃ m,Value m ∧ Silent t (rawUPack m) ∧ NumRep d.tag (rawProject (MFields PL L) CN 11 m) ∧
    (ValidLabels P d→∀ b e,LookupPath P R d b e→∀ k,NumRep b k→JRep g e (rawChildIndex (rawUPack m) k))

theorem IndexPackage.prefix {g : Nat} {P : Nat→Nat} {R : Nat→Nat→Nat} {d : Decorated} {t u : Term}
    (h : Silent t u) (r : IndexPackage g P R d u) : IndexPackage g P R d t := by
  obtain ⟨m,hm,e,ht,hr⟩:=r
  exact ⟨m,hm,silentTrans h e,ht,hr⟩

theorem IndexPackage.tagged {g : Nat} {P : Nat→Nat} {R : Nat→Nat→Nat} {d : Decorated} {t : Term}
    (r : IndexPackage g P R d t) : TaggedPackage d.tag t := by
  obtain ⟨m,hm,e,ht,_⟩:=r
  exact ⟨m,hm,e,ht⟩

theorem IndexPackage.read {g : Nat} {P : Nat→Nat} {R : Nat→Nat→Nat} {d : Decorated} {t : Term}
    (r : IndexPackage g P R d t) (hv : ValidLabels P d) (b : Nat) (e : Decorated) (h : LookupPath P R d b e)
    (k : Term) (hk : NumRep b k) : JRep g e (rawChildIndex t k) := by
  obtain ⟨m,hm,he,htag,hh⟩:=r
  exact JRep.prefix (silentAppL (silentSpec he J) _) (hh hv b e h k hk)

theorem IndexPackage.readRoot {g : Nat} {P : Nat→Nat} {R : Nat→Nat→Nat} {d : Decorated} {t : Term}
    (r : IndexPackage g P R d t) (hv : ValidLabels P d) : JRep g d (rawChildIndex t (rawChildTag t)) :=
  r.read hv _ _ (.root d hv.root) _ (taggedChildTag r.tagged)

theorem IndexPackage.normal {g : Nat} {P : Nat→Nat} {R : Nat→Nat→Nat} {d : Decorated} {t : Term}
    (r : IndexPackage g P R d t) : ∃ v,Silent t v ∧ Value v ∧ IndexPackage g P R d v := by
  obtain ⟨m,hm,he,ht,hh⟩:=r
  exact ⟨_,he,rawUPackValue m,⟨m,hm,.refl _,ht,hh⟩⟩

variable {g : Nat} {Δ : List Kind} {Γ : List Ty}

theorem nodeIndexPackageSub (valid : Tm g Δ Γ ValidTy) (before : Tm g Δ Γ BeforeTy)
    (tag : Tm g Δ Γ CN) (root : Tm g Δ Γ J) (seed : Tm g Δ Γ L) (child : Tm g Δ Γ ChildTy)
    (σ : Nat→Term) (P : Nat→Nat) (R : Nat→Nat→Nat) (d : Decorated)
    (ht : NumRep d.tag (tag.term.sub σ)) (hv : Value (tag.term.sub σ))
    (hp : MaskRep P (valid.term.sub σ)) (hr : CmpRep R (before.term.sub σ))
    (rootRep : ValidLabels P d→JRep g d (root.term.sub σ))
    (childRep : ValidLabels P d→∀ b e,LookupPath P R d b e→b≠d.tag→∀ k,NumRep b k→
      JRep g e (rawChildIndex (.app (child.term.sub σ) k) k)) :
    IndexPackage g P R d ((nodePackage valid before tag root seed child).term.sub σ) := by
  rw [nodePackageRaw,rawUPackSub]
  let m:=nodePayload valid before tag root seed child σ
  have hm : Value m:=nodeRawValue valid before tag root seed child σ
  have r : NumRep d.tag (rawProject (MFields PL L) CN 11 m) := by
    apply numRepPrefix _ ht
    unfold m nodePayload
    rw [nodeFieldsRaw,rawRecordSub]
    let xs := ((nodeFields valid before tag root seed child).values.terms).map (fun t=>t.sub σ)
    exact rawProjectEval (MFields PL L) CN 11 xs xs rfl (by decide)
      (nodeFieldsEvaluated valid before tag root seed child σ hv)
  refine ⟨m,hm,.refl _,r,?_⟩
  intro hvalid b e h k hk
  obtain ⟨u,hu,hvu,he⟩:=nodePayloadIndexRun valid before tag root seed child σ hv P R d.tag b k hp hr ht hk
  rw [ite_eq_right h.contains] at he
  by_cases hroot:b=d.tag
  · rw [ite_eq_left hroot] at he
    rw [h.atRoot hroot]
    exact JRep.prefix he (rootRep hvalid)
  · rw [ite_eq_right hroot] at he
    exact JRep.prefix he (childRep hvalid b e h hroot u hu)

#print axioms nodeIndexPackageSub
end NativeLongAsk.IterativeCollapseTerms
