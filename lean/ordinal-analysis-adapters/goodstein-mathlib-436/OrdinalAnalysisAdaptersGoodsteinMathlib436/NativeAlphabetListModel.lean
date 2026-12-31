import OrdinalAnalysisAdaptersGoodsteinMathlib436.NativeGoodsteinDomainCut

/-! The existing alphabet's numerical cons, head and tail laws in every
PRA model. These are the reusable finite-list arithmetic of the
successor well-order argument. -/
set_option autoImplicit false
set_option warningAsError true
namespace OrdinalProperties.Goodstein.Model
open Aperture Bridge Code
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open scoped Aperture.PRA.Packed
open BeeperPA.Ordinal.Coding BeeperPA.Ordinal.Coding.Model
open OrdinalProperties.Goodstein.Coded
variable {M:Type}[Ops M][Aperture.PRA.Model M]
attribute [local instance] Classical.propDecidable

theorem domainZeroOnly (a:M)(h:domainM Z a=O):a=Z:=by
  by_contra nz
  have hh:=((domainCheckIff _ _).mp h).2
  rw [consParts a nz,depthConsLe] at hh
  exact noSuccZ _ hh.1

theorem domainConsParts (e r j:M)(h:domainM (S j) (consN e r)=O):
    domainM j e=O∧domainM (S j) r=O:=by
  have h':= (domainCheckIff _ _).mp h
  have v:=validParts _ _ h'.1
  have d:=(depthConsLe (S j) e r).mp h'.2
  exact ⟨(domainCheckIff _ _).mpr ⟨v.1,lePred d.1⟩,(domainCheckIff _ _).mpr ⟨v.2.1,d.2⟩⟩

theorem domainHead (a j:M)(nz:a≠Z)(h:domainM (S j) a=O):
    domainM j (head a)=O:=by
  have e:=consParts a nz
  have h':=domainConsParts _ _ _ (e ▸ h)
  have hh:head a=F (P a):=rfl
  rw [hh];exact h'.1

theorem tailZeroM : tail (Z:M)=Z:=by unfold tail;rw [predZ,sndZ]
theorem domainTail (a j:M)(h:domainM (S j) a=O):
    domainM (S j) (tail a)=O:=by
  by_cases nz:a=Z
  · rw [nz,tailZeroM];exact zeroDomain _
  · have e:=consParts a nz
    have h':=domainConsParts _ _ _ (e ▸ h)
    exact h'.2

theorem domainDrop (a j k:M)(h:domainM (S j) a=O):
    domainM (S j) (drop k a)=O:=by
  refine Model.induction (fun i=>domainM (S j) (drop i a)=O)
    (by unfold domainM drop;pra_matrix) ?_ ?_ k
  · rw [dropZ];exact h
  · intro i ih;rw [dropS];exact domainTail _ _ ih

theorem domainSlot (a j k:M)(h:domainM (S j) a=O)(nz:drop k a≠Z):
    domainM j (slot k a)=O:=domainHead _ _ nz (domainDrop _ _ _ h)

theorem headWeakDecreasing (a:M)(h:validM a=O)(an:a≠Z)(tn:tail a≠Z):
    lessM (head a) (head (tail a))=Z:=by
  have e:=consParts a an
  have p:=validParts _ _ (e ▸ h)
  exact p.2.2.resolve_left tn

theorem weakLessTrans (a b c:M)(ab:lessM b a=Z)(bc:lessM c b=Z):
    lessM c a=Z:=by
  rcases lessBoolean c a with e|lt
  · exact e
  · by_cases ba:b=a
    · rw [ba] at bc;rw [bc] at lt;exact False.elim (Equations.nz _ lt.symm)
    · have hp:=pairOrderM b a
      rw [PairOrder,ite_eq_right ba] at hp
      have ga:lessM a b=O:=by
        rcases hp with p|p
        · rw [ab] at p;exact False.elim (Equations.nz _ p.1.symm)
        · exact p.2
      have t:=lessTrans c a b lt ga
      rw [bc] at t;exact False.elim (Equations.nz _ t.symm)

theorem headAtMost (a j k l:M)(ok:domainM (S j) a=O)(kl:k≤ₚl)(live:drop l a≠Z):
    lessM (slot k a) (slot l a)=Z:=by
  -- Reverse weak comparison: every later exponent is no greater than
  -- the earlier exponent. The finite-list induction is quantifier-free.
  have all:∀ i:M,k≤ₚi→drop i a≠Z→lessM (slot k a) (slot i a)=Z:=by
    intro i
    refine Model.induction (fun i=>k≤ₚi→drop i a≠Z→lessM (slot k a) (slot i a)=Z)
      (by unfold drop slot lessM LEq;pra_matrix) ?_ ?_ i
    · intro le _; have e:k=Z:=by unfold LEq at le;rw [subZ] at le;exact le
      rw [e,lessIrreflexive]
    · intro i ih le nz
      rcases leOrLt k i with kn|lt
      · have old:drop i a≠Z:=by
          intro z;rw [dropS,z,tailZeroM] at nz;exact nz rfl
        have vv:validM (drop i a)=O:=((domainCheckIff _ _).mp (domainDrop _ _ _ ok)).1
        have p:=headWeakDecreasing (drop i a) vv old (by rw [←dropS];exact nz)
        change lessM (slot i a) (head (tail (drop i a)))=Z at p
        rw [←dropS] at p
        exact weakLessTrans (slot (S i) a) (slot i a) (slot k a) p (ih kn old)
      · have eq:k=S i:=by
          rcases ltOrEq le with gt|e
          · exact False.elim (notLT _ (leTrans gt lt))
          · exact e
        rw [eq,lessIrreflexive]
  exact all l kl live

#print axioms domainZeroOnly
#print axioms domainSlot
#print axioms headAtMost
end OrdinalProperties.Goodstein.Model
