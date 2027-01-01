import OrdinalAnalysisAdaptersOrbitPositionsTyped436.RawOccurrences
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.GeneratedOccurrenceTree
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.RawTreeShape
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.DecoratedCoherence
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.GeneratedPackageCoherentIndex
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
namespace NativeLongAsk.IterativeCollapseTerms
open NativeLongAsk.OrderSemantic.OrbitPosition
open NativeQuery.NativeSelectedSemantics NativeLazyReceipt
open Abstract

theorem rawUPackInj {m n : Term} (h : rawUPack m=rawUPack n) : m=n := by
  have he : (m.tyRen (·+1)).ren (·+1)=(n.tyRen (·+1)).ren (·+1):=by simpa [rawUPack] using h
  have h₁:=congrArg (fun t=>t.plug (.var 0)) he
  unfold Term.plug at h₁
  rw [termSubRen,termSubRen,termSubId,termSubId] at h₁
  have h₂:=congrArg (fun t=>t.tyPlug IterativeCollapseTypes.L) h₁
  unfold Term.tyPlug at h₂
  rw [termTySubRen,termTySubRen,termTySubId,termTySubId] at h₂
  exact h₂

def OccurrenceAt (g : Nat) (P : Nat→Nat) (R : Nat→Nat→Nat) (d : Decorated) (m child : Term) : Prop :=
  NodeOrigin g d.tag P R m child ∧ IndexPackage g P R d (rawUPack m) ∧ match d with
    | .leaf a=>NodeSeedOrigin g a P R m child (rawLSucc rawLZero)
    | .succ a d=>∃ u,NodeSeedOrigin g a P R m child (rawChildHighIdentity u) ∧ TreeOccurrence g P R d u ∧ ∀ n k,NumRep n k→TreeOccurrence g P R d (.app child k)
    | .limit a cover ds=>∃ cs,NodeSeedOrigin g a P R m child (rawLNum (rawSeedChildren cs)) ∧ (∀ n k,NumRep n k→TreeOccurrence g P R (ds n) (.app cs k)) ∧ ∀ n k,NumRep n k→TreeOccurrence g P R (ds (cover n)) (.app child k)

theorem TreeOccurrence.actual {g : Nat} {P : Nat→Nat} {R : Nat→Nat→Nat} {d : Decorated} {t : Term} (r : TreeOccurrence g P R d t) :
    ∃ m child,Silent t (rawUPack m) ∧ OccurrenceAt g P R d m child := by
  cases d with
  | leaf a=>obtain ⟨i,m,c,e,h⟩:=r; exact ⟨m,c,e,h.origin,IndexPackage.after e i,h⟩
  | succ a d=>obtain ⟨i,m,c,u,e,h,rr,k⟩:=r; exact ⟨m,c,e,h.origin,IndexPackage.after e i,u,h,rr,k⟩
  | limit a cover ds=>obtain ⟨i,m,c,u,e,h,rr,k⟩:=r; exact ⟨m,c,e,h.origin,IndexPackage.after e i,u,h,rr,k⟩

theorem OccurrenceAt.child {g : Nat} {P : Nat→Nat} {R : Nat→Nat→Nat} {d e : Decorated} {m child : Term} (r : OccurrenceAt g P R d m child)
    (b : Nat) (h : childChoice d b=some e) (k : Term) (hk : NumRep b k) :
    TreeOccurrence g P R e (.app child k) := by
  cases d with
  | leaf a=>simp [childChoice] at h
  | succ a d=>simp [childChoice] at h; subst e; obtain ⟨u,hn,hh,hr⟩:=r.2.2;exact hr b k hk
  | limit a cover ds=>simp [childChoice] at h; subst e; obtain ⟨u,hn,hh,hr⟩:=r.2.2; exact hr b k hk

structure ActualOccurrence {I : Index} (C : CoherentTags I) (q : Nat→Nat→Nat) (g : Nat) (R : Nat→Nat→Nat) where
  d : Decorated
  coherent : DecoratedCoherent C q d.tag d
  m : Term
  childTerm : Term
  actual : OccurrenceAt g (validNumeral I) R d m childTerm

def ActualOccurrence.tag {I : Index} {C : CoherentTags I} {q : Nat→Nat→Nat} {g : Nat} {R : Nat→Nat→Nat}
    (o : ActualOccurrence C q g R) : Tags I := ⟨o.d.tag,o.coherent.valid⟩

theorem ActualOccurrence.witness {I : Index} {C : CoherentTags I} {q : Nat→Nat→Nat} {g : Nat} {R : Nat→Nat→Nat}
    (o : ActualOccurrence C q g R) : NodeWitness g o.m := o.actual.1.witness

theorem actualOccurrenceChildExists {I : Index} {C : CoherentTags I} {q : Nat→Nat→Nat} {g : Nat} {R : Nat→Nat→Nat}
    (e : Encoding I) (S : ImmediateSuccessors C) (hq : HasTagCover C q) (o : ActualOccurrence C q g R)
    (b : Tags I) (h : beforeTag b o.tag) (k : Term) (hk : NumRep b.val k) :
    ∃ c : ActualOccurrence C q g R, beforeTag c.tag o.tag ∧ (c.tag=b∨beforeTag b c.tag) ∧
      Silent (.app o.childTerm k) (rawUPack c.m) := by
  obtain ⟨t,ht,hco,hlt,hle⟩:=o.coherent.childChoice e S hq b.val b.property h
  obtain ⟨m,child,he,ho⟩:=(o.actual.child b.val ht k hk).actual
  let c : ActualOccurrence C q g R := ⟨t,hco,m,child,ho⟩
  refine ⟨c,hlt,?_,he⟩
  rcases hle with h|h
  · exact .inl (Subtype.ext h.symm)
  · exact .inr h

noncomputable def actualOccurrenceChild {I : Index} {C : CoherentTags I} {q : Nat→Nat→Nat} {g : Nat} {R : Nat→Nat→Nat}
    (e : Encoding I) (S : ImmediateSuccessors C) (hq : HasTagCover C q) (o : ActualOccurrence C q g R)
    (b : Tags I) (h : beforeTag b o.tag) (k : Term) (hk : NumRep b.val k) : ActualOccurrence C q g R :=
  Classical.choose (actualOccurrenceChildExists e S hq o b h k hk)

/-- A genuine raw occurrence roster of all represented packages; each
chosen child is the actual selected result on the particular numeral
representative k, not a canonical-code substitution. -/
noncomputable def actualOccurrences {I : Index} (C : CoherentTags I) (q : Nat→Nat→Nat) (g : Nat) (R : Nat→Nat→Nat)
    (e : Encoding I) (S : ImmediateSuccessors C) (hq : HasTagCover C q) :
    RawOccurrences (Tags I) beforeTag g where
  Occ:=ActualOccurrence C q g R
  tag:=ActualOccurrence.tag
  label:=Subtype.val
  package:=ActualOccurrence.m
  child:=actualOccurrenceChild e S hq
  childLess o b h k hk:=(Classical.choose_spec (actualOccurrenceChildExists e S hq o b h k hk)).1
  childContains o b h k hk:=(Classical.choose_spec (actualOccurrenceChildExists e S hq o b h k hk)).2.1

theorem actualChildSelected {I : Index} {C : CoherentTags I} {q : Nat→Nat→Nat} {g : Nat} {R : Nat→Nat→Nat}
    (e : Encoding I) (S : ImmediateSuccessors C) (hq : HasTagCover C q) (o : ActualOccurrence C q g R)
    (b : Tags I) (h : beforeTag b o.tag) (k : Term) (hk : NumRep b.val k) :
    Silent (.app o.childTerm k) (rawUPack (actualOccurrenceChild e S hq o b h k hk).m) :=
  (Classical.choose_spec (actualOccurrenceChildExists e S hq o b h k hk)).2.2

/-- The actual generated source reaches a node of this roster. -/
theorem generatedActualOccurrence {I : Index} {C : CoherentTags I} {q : Nat→Nat→Nat} {g : Nat} {R : Nat→Nat→Nat}
    (valid : Tm g [] [] ValidTy) (before : Tm g [] [] BeforeTy)
    (hp : NativeLongAsk.ParametricPR.Typed.MaskRep (validNumeral I) valid.term)
    (hr : NativeLongAsk.ParametricPR.Typed.CmpRep R before.term)
    (tree : Tm g [] [] IterativeCollapseTypes.J) {a : Nat} {d : Decorated}
    (hc : DecoratedCoherent C q a d) (r : JRep g d tree.term) :
    ∃ o : ActualOccurrence C q g R, o.d=d ∧ Silent (generatedPackage tree valid before).term (rawUPack o.m) := by
  obtain ⟨m,child,e,h⟩:=(generatedOccurrence valid before _ _ hp hr tree d r).actual
  have hc' : DecoratedCoherent C q d.tag d := by rw [hc.tag];exact hc
  exact ⟨⟨d,hc',m,child,h⟩,rfl,e⟩

#print axioms actualOccurrences
#print axioms actualChildSelected
#print axioms generatedActualOccurrence
end NativeLongAsk.IterativeCollapseTerms
