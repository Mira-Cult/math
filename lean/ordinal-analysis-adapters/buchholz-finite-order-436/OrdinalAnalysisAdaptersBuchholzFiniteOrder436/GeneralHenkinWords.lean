import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.GeneralWordModel
import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.GeneralHenkinExposure
import FiniteOrderAnalysis.HenkinExponentOrder
import FiniteOrderAnalysis.HenkinCollapseWellFounded
set_option autoImplicit false
set_option linter.unusedSectionVars false -- shared parameterized model context
open scoped Classical
namespace ClassicalBuchholz.GeneralObject.Words
open Z3Source Z3Source.Diagram
open Aperture.Bridge Aperture.Formula Aperture.Names Aperture.Names.Mixed
open Aperture.Names.Mixed.Numerics
open FiniteOrderAnalysis.HenkinPRAModel
open FiniteOrderAnalysis.HenkinNumericRecursion FiniteOrderAnalysis.HenkinOrderProduct
open FiniteOrderAnalysis.HenkinDefinableOrders FiniteOrderAnalysis.HenkinExponentOrder
open FiniteOrderAnalysis.HenkinCollapseWellFounded
open ClassicalBuchholz.GeneralNumeric.ModelSyntax
open ClassicalBuchholz.GeneralObject.Compare
open ClassicalBuchholz.GeneralObject.Generators
open ClassicalBuchholz.GeneralObject.Legality
open ClassicalBuchholz.GeneralObject.Exposure
noncomputable section
variable {B : Base} [TagInput (Q B)] [TagLaws B]
local notation "pairN" => Aperture.PRA.Packed.pairN
local notation "idx" => Aperture.PRA.Packed.F
local notation "arg" => Aperture.PRA.Packed.G
local notation "cw" => Aperture.PRA.Packed.consN

theorem packedPush (p w : Q B) : cw p w = push p w := by
  unfold Aperture.PRA.Packed.consN Numerics.push
  rw [succExact]
  congr 1
theorem unflattenPush (p w : Q B) : unflatten (push p w)=node (idx p) (arg p) (unflatten w) := by
  rw [←packedPush,unflattenCons]

theorem flattenRoundtrip : ∀ t : Q B, unflatten (flatten t)=t := by
  apply strongInduction (P:=fun t=>unflatten (flatten t)=t)
  · have t := Term.here B base
    exact same (Term.one unflattenPR (Term.one flattenPR t)) t
  · intro t ih
    rcases rawCases t with e|⟨i,a,s,e⟩
    · rw [e,flattenZero,unflattenZero]
    · subst t
      rw [flattenNode,unflattenCons,Aperture.PRA.Packed.fstPair,Aperture.PRA.Packed.sndPair,
        ih s ((packedLT _ _).mp (nodeTail i a s))]

theorem unflattenRoundtrip : ∀ w : Q B, flatten (unflatten w)=w := by
  apply strongInduction (P:=fun w=>flatten (unflatten w)=w)
  · have w := Term.here B base
    exact same (Term.one flattenPR (Term.one unflattenPR w)) w
  · intro w ih
    rcases Numerics.word w with e|⟨p,t,e⟩
    · rw [e,←zeroExact B,unflattenZero,flattenZero]
    · subst w
      rw [unflattenPush,flattenNode,Aperture.PRA.Packed.decodePair,ih t (tail_lt _ _),packedPush]

theorem pTrans {a b c : Q B} (h : PBefore a b) (g : PBefore b c) : PBefore a c := by
  rcases h with h|⟨he,h⟩ <;> rcases g with g|⟨ge,g⟩
  · exact Or.inl (tagTrans h g)
  · exact Or.inl (ge ▸ h)
  · exact Or.inl (he ▸ g)
  · exact Or.inr ⟨he.trans ge,lessTrans _ _ _ h g⟩

theorem pIrrefl (p : Q B) : ¬PBefore p p := by
  rintro (h|⟨_,h⟩)
  · exact tagIrrefl _ h
  · exact lessIrrefl _ h

theorem pairEta (p q : Q B) (ei : idx p=idx q) (ea : arg p=arg q) : p=q := by
  rw [←Aperture.PRA.Packed.decodePair p,←Aperture.PRA.Packed.decodePair q,ei,ea]

def Good (P : Q B→Prop) (w : Q B) :=
  Legal (unflatten w) ∧ ∀ r, Ex 0 (unflatten w) r → P r

def WBefore (P : Q B→Prop) (y x : Q B) :=
  Good P y ∧ Good P x ∧ Less (unflatten y) (unflatten x)

theorem goodSeen {P : Q B→Prop} (v : UnaryVisible B P) : UnaryVisible B (Good P) := by
  intro Y a w hr wt
  have u := Term.one unflattenPR wt
  refine Form.conj (legalSeen hr u) ?_
  apply allQ
  have r := Term.here B a
  exact Form.arr (exSeen (hr.next .nat) (Term.fixed (hr.next .nat) 0) u.old r) (v (hr.next .nat) r)

theorem wBeforeSeen {P : Q B→Prop} (v : UnaryVisible B P) : BinaryVisible B (WBefore P) := by
  intro Y a y x hr yt xt
  exact Form.conj (goodSeen v hr yt) (Form.conj (goodSeen v hr xt)
    (lessSeen hr (Term.one unflattenPR yt) (Term.one unflattenPR xt)))

theorem pushGood {P : Q B→Prop} {p w : Q B} (h : Good P (push p w)) : Good P w ∧ P p := by
  unfold Good at h
  rw [unflattenPush] at h
  obtain ⟨hp,hwt,_,_⟩ := (legalNodeIff _ _ _).mp h.1
  exact ⟨⟨hwt,fun r hr=>h.2 r ((childrenNode _ _ _ _).mpr (Or.inl hr))⟩,
    h.2 p ((childrenNode _ _ _ _).mpr (Or.inr (Aperture.PRA.Packed.decodePair _)))⟩

theorem pushCompare {P : Q B→Prop} {p q y x : Q B} (h : WBefore P (push p y) (push q x)) :
    Restrict P PBefore p q ∨ (p=q ∧ WBefore P y x) := by
  obtain ⟨gy,py⟩ := pushGood h.1
  obtain ⟨gx,px⟩ := pushGood h.2.1
  have hc := h.2.2
  rw [unflattenPush,unflattenPush,lessNode] at hc
  rcases hc with ht|⟨e,⟨g,h⟩|⟨_,h⟩⟩
  · exact Or.inl ⟨py,px,Or.inl ht⟩
  · exact Or.inr ⟨pairEta _ _ e g,gy,gx,h⟩
  · exact Or.inl ⟨py,px,Or.inr ⟨e,h⟩⟩

theorem pushNonincreasing {P : Q B→Prop} {p w : Q B} (h : Good P (push p w)) :
    Good P w ∧ (w≠0 → head w=p ∨ Restrict P PBefore (head w) p) := by
  have g := pushGood h
  refine ⟨g.1,?_⟩
  intro nz
  rcases Numerics.word w with e|⟨q,t,e⟩
  · exact False.elim (nz e)
  · subst w
    have pq := (pushGood g.1).2
    have hh := h.1
    rw [unflattenPush,unflattenPush] at hh
    have hh := (legalNodeIff _ _ _).mp hh |>.2.2.2.1
    unfold HeadGood at hh
    rw [headGoodNode,oneExact,zeroExact] at hh
    rw [head_push]
    by_cases hj : tagBefore (idx q) (idx p)
    · exact Or.inr ⟨pq,g.2,Or.inl hj⟩
    · rw [ite_eq_right hj] at hh
      by_cases he : idx p=idx q
      · rw [ite_eq_left he] at hh
        by_cases ea : arg p=arg q
        · exact Or.inl (pairEta _ _ he.symm ea.symm)
        · rw [ite_eq_right ea] at hh
          exact Or.inr ⟨pq,g.2,Or.inr ⟨he.symm,hh⟩⟩
      · rw [ite_eq_right he] at hh
        exact False.elim (S_ne_zero _ hh.symm)

def wordSpec {P : Q B→Prop} (v : UnaryVisible B P) : WordSpec B (Restrict P PBefore) where
  good := Good P
  before := WBefore P
  goodSeen := goodSeen v
  beforeSeen := wBeforeSeen v
  empty y h := by
    have hh := h.2.2
    rw [←zeroExact B,unflattenZero,zeroExact] at hh
    exact lessZeroRight _ hh
  cons _ _ _ _ h := pushCompare h
  nonincreasing _ _ h := pushNonincreasing h

theorem preserve (P : Q B→Prop) (v : UnaryVisible B P) (wf : NoBad B (Restrict P PBefore)) :
    NoBad B (Restrict (fun t=>PLegal t ∧ Supports (fun r t=>Children t r) P t) (fun t u=>Less (arg t) (arg u))) := by
  let W := wordSpec v
  have wt : NoBad B (Guard W (fun _=>True)) :=
    exponentNoBad W (restrictVisible v pbSeen) wf
      (fun a b c h g=>⟨h.1,g.2.1,pTrans h.2.2 g.2.2⟩)
      (fun a b h g=>pIrrefl _ (pTrans h.2.2 g.2.2))
  rintro ⟨A,⟨x,hx⟩,step⟩
  let map (p : Q B) := flatten (arg p)
  have mv : VisibleMap B map := fun h t=>Term.one flattenPR (Term.one Aperture.Code.second t)
  obtain ⟨C,hC⟩ := (unaryPredicate (mapImageVisible A (keep:=fun _=>True) (trueVisible B) mv)).comprehension B.enough
  have cv (w : Q B) : Mem B C w ↔ mapImage B A (fun _=>True) map w :=
    by simpa only [Mem,lit_raw] using hC (raw w)
  apply wt
  refine ⟨C,⟨map x,(cv _).mpr ⟨x,hx,trivial,rfl⟩⟩,?_⟩
  intro w hw
  obtain ⟨p,hp,_,rfl⟩ := (cv w).mp hw
  obtain ⟨q,hq,hqP,hpP,hqp⟩ := step p hp
  have gg (t : Q B) (h : PLegal t ∧ Supports (fun r t=>Children t r) P t) : Good P (map t) := by
    unfold Good map
    rw [flattenRoundtrip]
    exact ⟨h.1.1,h.2⟩
  have gq := gg q hqP
  have gp := gg p hpP
  refine ⟨map q,(cv _).mpr ⟨q,hq,trivial,rfl⟩,gq,gp,trivial,trivial,gq,gp,?_⟩
  unfold map
  rw [flattenRoundtrip,flattenRoundtrip]
  exact hqp

#print axioms flattenRoundtrip
#print axioms preserve
end
end ClassicalBuchholz.GeneralObject.Words
