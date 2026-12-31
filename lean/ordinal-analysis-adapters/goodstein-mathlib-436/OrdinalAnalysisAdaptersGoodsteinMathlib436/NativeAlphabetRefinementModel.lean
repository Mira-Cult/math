import OrdinalAnalysisAdaptersGoodsteinMathlib436.NativeAlphabetPrefixModel

/-! Finite block refinement for the exact CNF order.  These lemmas are
the arithmetic core of the minimum-element successor WO argument. -/
set_option autoImplicit false
set_option warningAsError true
namespace OrdinalProperties.Goodstein.Model
open Aperture Bridge Code
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open scoped Aperture.PRA.Packed
open BeeperPA.Ordinal.Coding.Model
variable {M:Type}[Ops M][Aperture.PRA.Model M]
attribute [local instance] Classical.propDecidable

theorem prefixSymm (a b k:M)(h:prefixMTest k a b=O):prefixMTest k b a=O:=
  (prefixMTestIff _ _ _).mpr (fun i hi=>let p:=(prefixMTestIff _ _ _).mp h i hi;⟨p.2.1,p.1,p.2.2.symm⟩)

theorem prefixTrans (a b c k:M)(ab:prefixMTest k a b=O)(bc:prefixMTest k b c=O):
    prefixMTest k a c=O:=
  (prefixMTestIff _ _ _).mpr (fun i hi=>let p:=(prefixMTestIff _ _ _).mp ab i hi;
    let q:=(prefixMTestIff _ _ _).mp bc i hi;⟨p.1,q.2.1,p.2.2.trans q.2.2⟩)

theorem prefixEmpty (a b:M):prefixMTest Z a b=O:=
  (prefixMTestIff _ _ _).mpr (fun _i hi=>False.elim (noSuccZ _ hi))

theorem prefixRestrict (a b k l:M)(kl:k≤ₚl)(h:prefixMTest l a b=O):prefixMTest k a b=O:=
  (prefixMTestIff _ _ _).mpr (fun i hi=>(prefixMTestIff _ _ _).mp h i (leTrans hi kl))

theorem prefixExtend (a b k m:M)(base:prefixMTest k a b=O)
    (extra:prefixMTest m (drop k a) (drop k b)=O):prefixMTest (k⊕ₚm) a b=O:=by
  apply (prefixMTestIff _ _ _).mpr
  intro i hi
  rcases leOrLt k i with le|lt
  · let j:=i⊖ₚk
    have eq:k⊕ₚj=i:=invSub k i le
    have jl:j<ₚm:=by
      by_contra ne
      have ml:m≤ₚj:=(leOrLt _ _).resolve_right ne
      have hh:=leAddLeft k ml
      rw [eq] at hh
      exact notLT _ (leTrans hi hh)
    have v:=(prefixMTestIff _ _ _).mp extra j jl
    rw [←dropPlus,←dropPlus,eq] at v
    have sl (a:M):slot j (drop k a)=slot i a:=by unfold slot;rw [←dropPlus,eq]
    exact ⟨v.1,v.2.1,(sl a).symm.trans (v.2.2.trans (sl b))⟩
  · exact (prefixMTestIff _ _ _).mp base i lt

theorem headLessOrEq (a b:M)(an:a≠Z)(bn:b≠Z)(h:lessM a b=O):
    lessM (head a) (head b)=O∨head a=head b:=by
  by_cases eq:head a=head b
  · exact Or.inr eq
  · have e:a=consN (head a) (tail a):=consParts a an
    have f:b=consN (head b) (tail b):=consParts b bn
    have h':lessM (consN (head a) (tail a)) (consN (head b) (tail b))=O:=congrArg₂ lessM e f ▸ h
    rw [lessCons,ite_eq_right eq] at h'
    exact Or.inl h'

theorem leadingEndLess (a j:M)(ok:domainM (S j) a=O)(_nz:a≠Z)
    (live:drop (leadCount a (head a)) a≠Z):
    lessM (head (drop (leadCount a (head a)) a)) (head a)=O:=by
  let k:=leadCount a (head a)
  have nEq:head (drop k a)≠head a:=fun eq=>(leadCountSpec a (head a)).2 ⟨live,eq⟩
  have weak:=headAtMost a j Z k ok (leZ _) live
  change lessM (head (drop Z a)) (head (drop k a))=Z at weak
  rw [dropZ] at weak
  have p:=pairOrderM (head (drop k a)) (head a)
  rw [PairOrder,ite_eq_right nEq] at p
  rcases p with l|r
  · exact l.1
  · rw [weak] at r;exact False.elim (Equations.nz _ r.2.symm)

theorem leadingShared (a b e k:M)
    (ha:k≤ₚleadCount a e)(hb:k≤ₚleadCount b e):prefixMTest k a b=O:=by
  apply (prefixMTestIff _ _ _).mpr
  intro i hi
  have u:=(leadCountSpec a e).1 i (leTrans hi ha)
  have v:=(leadCountSpec b e).1 i (leTrans hi hb)
  exact ⟨u.1,v.1,u.2.trans v.2.symm⟩

theorem shorterLeadLess (a b e j:M)(ok:domainM (S j) a=O)(an:a≠Z)(ae:head a=e)
    (h:leadCount a e<ₚleadCount b e):lessM a b=O:=by
  let k:=leadCount a e
  have pref:=leadingShared a b e k (leR _) (leTrans (leStep _) h)
  rw [prefixCut _ _ _ pref]
  have bLive:drop k b≠Z:=((leadCountSpec b e).1 k h).1
  by_cases az:drop k a=Z
  · rw [az];exact lessZeroLeft _ bLive
  · have aLower:lessM (head (drop k a)) e=O:=by
      have gg:=leadingEndLess a j ok an (by rw [ae];exact az)
      simpa only [ae,k] using gg
    have hb:head (drop k b)=e:=((leadCountSpec b e).1 k h).2
    have eqA:drop k a=consN (head (drop k a)) (tail (drop k a)):=consParts _ az
    have eqB:drop k b=consN (head (drop k b)) (tail (drop k b)):=consParts _ bLive
    have l:lessM (head (drop k a)) (head (drop k b))=O:=hb.symm ▸ aLower
    have p:=lessOfHeads _ (tail (drop k a)) _ (tail (drop k b)) l
    exact (congrArg₂ lessM eqA eqB).symm ▸ p

#print axioms prefixExtend
#print axioms leadingEndLess
#print axioms shorterLeadLess
end OrdinalProperties.Goodstein.Model
