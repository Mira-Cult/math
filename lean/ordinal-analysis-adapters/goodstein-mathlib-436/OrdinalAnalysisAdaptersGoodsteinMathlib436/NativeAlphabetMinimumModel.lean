import OrdinalAnalysisAdaptersGoodsteinMathlib436.NativeAlphabetClassModel

/-! Minimum preservation via one minimal bad bound. This proof works
in nonstandard PRA number models. It uses only minimum principles for
two specified arithmetically definable predicates (not arbitrary
external subsets of the model). The literal source instantiation is
a separate theorem. -/
set_option autoImplicit false
set_option warningAsError true
namespace OrdinalProperties.Goodstein.Model
open Aperture Bridge Code
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open scoped Aperture.PRA.Packed
open BeeperPA.Ordinal.Coding.Model
variable {M:Type}[Ops M][Aperture.PRA.Model M]
attribute [local instance] Classical.propDecidable

def ClassSet (A:M→Prop)(j k p e a:M):Prop := A a∧ClassCore j k p e a
def BadClass (A:M→Prop)(j k p e:M):Prop :=
  (∃ a,ClassSet A j k p e a)∧
    ∀ a,ClassSet A j k p e a→∃ b,ClassSet A j k p e b∧lessM b a=O
def BadBound (A:M→Prop)(j e:M):Prop :=
  domainM j e=O ∧ ∃ k p,BadClass A j k p e
def CountCandidate (A:M→Prop)(j k p e m:M):Prop :=
  ∃ a,ClassSet A j k p e a∧drop k a≠Z∧head (drop k a)=e∧leadCount (drop k a) e=m

theorem badClassLive (A:M→Prop)(j k p e a:M)(bad:BadClass A j k p e)(mem:ClassSet A j k p e a):
    drop k a≠Z:=by
  intro z
  obtain ⟨b,bm,lt⟩:=bad.2 a mem
  rw [classEmptySuffixMinimal j k p e a b mem.2 bm.2 z] at lt
  exact Equations.nz _ lt.symm

theorem classLowerSubset (j k p e f a:M)(ac:ClassCore j k p f a)(fe:lessM e f=Z):
    ClassCore j k p e a:=by
  refine ⟨ac.1,ac.2.1,?_⟩
  rcases ac.2.2 with z|lt
  · exact Or.inl z
  · exact Or.inr (weakLessTrans _ _ _ lt fe)

theorem badClassLowerBound (A:M→Prop)(j k p e f a:M)(bad:BadClass A j k p e)
    (mem:ClassSet A j k p e a)(ae:head (drop k a)=f):
    BadClass A j k p f:=by
  have live:=badClassLive _ _ _ _ _ _ bad mem
  have reverse:lessM e f=Z:=ae ▸ mem.2.2.2.resolve_left live
  refine ⟨⟨a,mem.1,mem.2.1,mem.2.2.1,Or.inr ?_⟩,?_⟩
  · rw [ae,lessIrreflexive]
  · intro b bm
    have old:ClassSet A j k p e b:=⟨bm.1,classLowerSubset _ _ _ _ _ _ bm.2 reverse⟩
    obtain ⟨c,cm,lt⟩:=bad.2 b old
    exact ⟨c,⟨cm.1,classCut _ _ _ _ _ _ _ cm.2 bm.2 lt⟩,lt⟩

/-- Minimum preservation for a fixed set in a possibly nonstandard
number model. The two predicate-minimum hypotheses are restricted to
the exact arithmetical BadBound and CountCandidate formulas. -/
theorem finiteAlphabetMinimumPreserves (A:M→Prop)(j:M)
    (badMin:(∃ e,BadBound A j e)→∃ e,BadBound A j e∧
      ∀ f,BadBound A j f→lessM f e≠O)
    (countMin:∀ k p e,(∃ m,CountCandidate A j k p e m)→∃ m,CountCandidate A j k p e m∧
      ∀ m',CountCandidate A j k p e m'→m≤ₚm')
    (nonempty:∃ a,A a∧domainM (S j) a=O):
    ∃ a,A a∧domainM (S j) a=O∧∀ b,A b→domainM (S j) b=O→lessM b a≠O:=by
  by_contra no
  have descend (a:M)(sa:A a)(ad:domainM (S j) a=O):
      ∃ b,A b∧domainM (S j) b=O∧lessM b a=O:=by
    by_contra n
    apply no
    refine ⟨a,sa,ad,?_⟩
    intro b sb bd lt
    exact n ⟨b,sb,bd,lt⟩
  obtain ⟨a,sa,ad⟩:=nonempty
  have an:a≠Z:=by
    intro z
    obtain ⟨b,_,_,lt⟩:=descend a sa ad
    rw [z,lessZeroRight] at lt;exact Equations.nz _ lt.symm
  let e:=head a
  have ed:domainM j e=O:=domainHead _ _ an ad
  have base:BadClass A j Z Z e:=by
    refine ⟨⟨a,sa,ad,prefixEmpty _ _,Or.inr ?_⟩,?_⟩
    · rw [dropZ];exact lessIrreflexive _
    · intro b bm
      obtain ⟨c,sc,cd,lt⟩:=descend b bm.1 bm.2.1
      have bn:b≠Z:=by intro z;rw [z,lessZeroRight] at lt;exact Equations.nz _ lt.symm
      refine ⟨c,⟨sc,cd,prefixEmpty _ _,?_⟩,lt⟩
      rw [dropZ]
      by_cases cn:c=Z
      · exact Or.inl cn
      · have bb:=bm.2.2.2
        rw [dropZ] at bb
        have bound:=bb.resolve_left bn
        apply Or.inr
        rcases headLessOrEq c b cn bn lt with low|eq
        · have po:=pairOrderM (head c) (head b)
          have ne:head c≠head b:=by intro e;rw [e,lessIrreflexive] at low;exact Equations.nz _ low.symm
          rw [PairOrder,ite_eq_right ne] at po
          rcases po with p|p
          · exact weakLessTrans _ _ _ p.2 bound
          · rw [low] at p;exact False.elim (Equations.nz _ p.1)
        · rw [eq];exact bound
  obtain ⟨e,ebad,emin⟩:=badMin ⟨e,ed,Z,Z,base⟩
  obtain ⟨k,p,bad⟩:=ebad.2
  have heads (a:M)(mem:ClassSet A j k p e a):drop k a≠Z∧head (drop k a)=e:=by
    have live:=badClassLive _ _ _ _ _ _ bad mem
    refine ⟨live,?_⟩
    have bound:=mem.2.2.2.resolve_left live
    by_contra ne
    have po:=pairOrderM (head (drop k a)) e
    rw [PairOrder,ite_eq_right ne] at po
    rcases po with pp|pp
    · have small:=pp.1
      have new:BadBound A j (head (drop k a)):=⟨domainHead _ _ live (domainDrop _ _ _ mem.2.1),k,p,
        badClassLowerBound _ _ _ _ _ _ _ bad mem rfl⟩
      exact emin _ new small
    · rw [bound] at pp;exact Equations.nz _ pp.2.symm
  obtain ⟨a,am⟩:=bad.1
  have h:=heads a am
  obtain ⟨m,cm,mmin⟩:=countMin k p e ⟨_,a,am,h.1,h.2,rfl⟩
  obtain ⟨q,qmem,ql,qe,qcount⟩:=cm
  have mq:=qcount.symm
  have mn:m≠Z:=by rw [mq,←qe];exact leadCountPositive _ ql
  have lower (a:M)(am:ClassSet A j k p e a):m≤ₚleadCount (drop k a) e:=
    mmin _ ⟨a,am,(heads a am).1,(heads a am).2,rfl⟩
  let f:=head (drop (k⊕ₚm) q)
  by_cases empty:drop (k⊕ₚm) q=Z
  · obtain ⟨a,am,lt⟩:=bad.2 q qmem
    have pre:=prefixTrans _ _ _ _ am.2.2.1 (prefixSymm _ _ _ qmem.2.2.1)
    have cmp:lessM (drop k a) (drop k q)=O:=(prefixCut _ _ _ pre).symm ▸ lt
    have ma:m=leadCount (drop k a) e:=by
      rcases ltOrEq (lower a am) with l|eq
      · have rev:=shorterLeadLess (drop k q) (drop k a) e j (domainDrop _ _ _ qmem.2.1) ql qe
          (mq ▸ l)
        have bot:=lessTrans _ _ _ cmp rev
        rw [lessIrreflexive] at bot;exact False.elim (Equations.nz _ bot.symm)
      · exact eq
    have pr:=prefixRefinement k m a q e pre (ma ▸ leR _) (mq ▸ leR _)
    rw [prefixCut _ _ _ pr,empty,lessZeroRight] at lt
    exact Equations.nz _ lt.symm
  · have small:lessM f e=O:=by
      have h:=leadingEndLess (drop k q) j (domainDrop _ _ _ qmem.2.1) ql
        (by rw [qe,←mq,←dropPlus];exact empty)
      rw [qe,←mq,←dropPlus] at h
      exact h
    have fd:domainM j f=O:=domainHead _ _ empty (domainDrop _ _ _ qmem.2.1)
    have new:BadClass A j (k⊕ₚm) q f:=by
      refine ⟨⟨q,qmem.1,?_⟩,?_⟩
      · dsimp [f]
        rw [mq]
        exact classRepresentative _ _ _ _ _ qmem.2 ql qe
      · intro b bm
        have old:ClassSet A j k p e b:=⟨bm.1,classSubsetRefined _ _ _ _ _ _ _ qmem.2 qe _ mq mn bm.2⟩
        obtain ⟨a,am,lt⟩:=bad.2 b old
        have h:=heads a am
        exact ⟨a,⟨am.1,classRefinedDown _ _ _ _ _ _ _ _ _ qmem.2 qe mq mn small
          am.2 h.1 h.2 (lower a am) bm.2 lt⟩,lt⟩
    exact emin f ⟨fd,k⊕ₚm,q,new⟩ small

#print axioms finiteAlphabetMinimumPreserves
end OrdinalProperties.Goodstein.Model
