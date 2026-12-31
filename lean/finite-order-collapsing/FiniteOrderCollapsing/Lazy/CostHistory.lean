import FiniteOrderCollapsing.Lazy.CostFundamental
import OrdinalAnalysis.OperatorHistories
set_option autoImplicit false
namespace FiniteTrace.LazyMajorant
open StructuralMajorant
open OrdinalAnalysis

/-- Actual lazy-cost descent through a single accepted receipt,
including all private cost summands and every family selection. -/
def CostStep (d c : CostD) : Prop := ∃ i r,next c i r=some d

theorem alignedAcc {d : CostD} {c : Cost} (h : Aligned d c) (g : GoodCost c) :
    Acc CostStep d := by
  induction g generalizing d with
  | one =>
    constructor
    intro q ⟨i,r,hr⟩
    rcases syncedChildren h .one i with hn|⟨r',s',d',c',hd,hc,ha,hg⟩
    · rw [hn.1 r] at hr; contradiction
    · simp [certifiedChild] at hc
  | @sum parts hg ih =>
    constructor
    intro q ⟨i,r,hr⟩
    rcases syncedChildren h (.sum hg) i with hn|⟨r',s',d',c',hd,hc,ha,hg'⟩
    · rw [hn.1 r] at hr; contradiction
    · obtain ⟨_,he⟩:=nextUnique hd hr
      subst q
      simp only [certifiedChild] at hc
      split at hc
      · exact ih c' (List.mem_of_getElem? hc) ha
      · contradiction
  | @family fam x fm fa fv yv c hm ha hg ih =>
    constructor
    intro q ⟨i,r,hr⟩
    rcases syncedChildren h (.family fm fa fv yv c hm ha hg) i with hn|⟨r',s',d',c',hd,hc,hal,hg'⟩
    · rw [hn.1 r] at hr; contradiction
    · obtain ⟨_,he⟩:=nextUnique hd hr
      subst q
      obtain ⟨s,hs⟩:=familyCertificate (hm i) (ha i)
      change certifiedChild (.applyCosts fam x) i s=some (c i) at hs
      have he:=childCertificateUnique hc hs
      subst s
      have he':=Option.some.inj (hc.symm.trans hs)
      subst c'
      exact ih i hal

/-- Finite numeric prefix paths ending at an actual lazy cost state. -/
inductive Walk : CostD→List Nat→CostD→Prop where
  | nil (d) : Walk d [] d
  | cons {d q r : CostD} {i : Nat} {w : List Nat} {a : Receipt} :
      next d i a=some q → Walk q w r → Walk d (i::w) r

theorem Walk.unique {d q r : CostD} {w : List Nat} (h : Walk d w q) (h' : Walk d w r) : q=r := by
  induction h generalizing r with
  | nil=>cases h';rfl
  | cons he h ih =>
    cases h' with
    | cons he' h' =>
      obtain ⟨_,heq⟩:=nextUnique he he'
      subst heq
      exact ih h'

theorem Walk.append {d q r : CostD} {u v : List Nat} (h : Walk d u q) (g : Walk q v r) :
    Walk d (u++v) r := by
  induction h with
  | nil=>exact g
  | cons he h ih=>exact .cons he (ih g)

theorem Walk.split {d r : CostD} {u v : List Nat} (h : Walk d (u++v) r) :
    ∃ q,Walk d u q∧Walk q v r := by
  induction u generalizing d with
  | nil=>exact ⟨d,.nil _,h⟩
  | cons i u ih=>
    cases h with
    | cons he h=>
      obtain ⟨q,hu,hv⟩:=ih h
      exact ⟨q,.cons he hu,hv⟩

def legalPrefix (d : CostD) (w : List Nat) : Prop := ∃ q,Walk d w q

theorem legalPrefix_closed (d : CostD) (u v : List Nat) :
    legalPrefix d (u++v) → legalPrefix d u := by
  rintro ⟨r,hr⟩
  obtain ⟨q,hq,_⟩:=hr.split
  exact ⟨q,hq⟩

theorem prefixAcc {d q : CostD} {u : List Nat} (h : Walk d u q)
    (hacc : Acc CostStep q) : Acc (DecoratedHistory.digitStep (legalPrefix d)) u := by
  induction hacc generalizing u with
  | intro q _ ih =>
    constructor
    intro p hp
    obtain ⟨⟨r,hr⟩,i,rfl⟩:=hp
    obtain ⟨q',hq,hqr⟩:=hr.split
    have he:=h.unique hq
    subst q'
    cases hqr with
    | cons he hnil=>
      cases hnil
      exact ih _ ⟨_,_,he⟩ (h.append (.cons he (.nil _)))

theorem prefixWF {d : CostD} (hacc : Acc CostStep d) :
    WellFounded (DecoratedHistory.digitStep (legalPrefix d)) := by
  constructor
  intro u
  by_cases h : legalPrefix d u
  · obtain ⟨q,hq⟩:=h
    have acc (d q : CostD) (u : List Nat) (h : Walk d u q) (ha : Acc CostStep d) :
        Acc CostStep q := by
      induction h with
      | nil=>exact ha
      | cons he h ih=>exact ih (ha.inv ⟨_,_,he⟩)
    exact prefixAcc hq (acc _ _ _ hq hacc)
  · constructor
    intro p hp
    obtain ⟨hp,i,rfl⟩:=hp
    exact False.elim (h (legalPrefix_closed d u [i] hp))

theorem typedRootAcc {g m a} (d : Aperture.Tier.Native.CBV g [] m a) :
    Acc CostStep (.root (emit m)) := by
  obtain ⟨f,c,v,h,hg⟩:=typedCost d
  exact alignedAcc (.root h) (goodPair _ _ .one hg)

def typedRootPrefixDilator {g m a} (d : Aperture.Tier.Native.CBV g [] m a) :
    Capability.Operator.DilatorSpec (DecoratedHistory.language (legalPrefix (.root (emit m)))) :=
  DecoratedHistory.decoratedDilator _ (legalPrefix_closed _) (prefixWF (typedRootAcc d))

#print axioms alignedAcc
#print axioms prefixWF
#print axioms typedRootPrefixDilator
end FiniteTrace.LazyMajorant
