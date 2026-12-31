import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.GeneralExposureModel
import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.GeneralHenkinLegal
set_option autoImplicit false
set_option linter.unusedSectionVars false -- shared parameterized model context
open scoped Classical
namespace ClassicalBuchholz.GeneralObject.Exposure
open Z3Source Z3Source.Diagram
open Aperture.Bridge Aperture.Formula Aperture.Names Aperture.Names.Mixed
open Aperture.Names.Mixed.Numerics
open FiniteOrderAnalysis.HenkinPRAModel
open ClassicalBuchholz.GeneralNumeric.ModelSyntax
open ClassicalBuchholz.GeneralObject.Compare
open ClassicalBuchholz.GeneralObject.Generators
open ClassicalBuchholz.GeneralObject.Legality
open scoped Aperture.PRA.Packed
noncomputable section
variable {B : Base} [TagInput (Q B)] [TagLaws B]
local notation "pairN" => Aperture.PRA.Packed.pairN
local notation "idx" => Aperture.PRA.Packed.F
local notation "arg" => Aperture.PRA.Packed.G

def Ex (i t r : Q B) := expose i t r=S 0

theorem exTerm {Y : Type} {a : Y→Assign.Map} {i t r : Y→Q B}
    (it : Term a i) (tt : Term a t) (rt : Term a r) :
    Term a (fun y=>expose (i y) (t y) (r y)) := by
  apply Term.application (exposePR (TagInput.cmp (M:=Q B)))
  intro k
  cases k using Fin.cases with
  | zero => exact tt
  | succ k =>
    cases k using Fin.cases with
    | zero => exact it
    | succ k =>
      cases k using Fin.cases with
      | zero => exact rt
      | succ k=>exact Fin.elim0 k

theorem exSeen {Y : Type} {a : Y→Assign.Map} {i t r : Y→Q B}
    (hr : Rich a) (it : Term a i) (tt : Term a t) (rt : Term a r) :
    Form B.table a (fun y=>Ex (i y) (t y) (r y)) :=
  same (exTerm it tt rt) (Term.fixed hr (S 0))

theorem exBit : ∀ t i r : Q B, expose i t r=0 ∨ expose i t r=S 0 := by
  apply strongInduction (P:=fun t=>∀ i r, expose i t r=0 ∨ expose i t r=S 0)
  · apply allQ; apply allQ
    have t := (Term.here B base).old (s:=.nat) |>.old (s:=.nat)
    have i := (Term.here B (ext .nat base)).old (s:=.nat)
    have r := Term.here B (ext .nat (ext .nat base))
    have hr := ((root.next .nat).next .nat).next .nat
    exact Form.disj (same (exTerm i t r) (Term.fixed hr 0)) (exSeen hr i t r)
  · intro t ih i r
    rcases rawCases t with e|⟨j,a,s,e⟩
    · rw [e,exposeZero,zeroExact]; exact Or.inl rfl
    · subst t
      rw [exposeNode,zeroExact,oneExact]
      split
      · split
        · exact ih a ((packedLT _ _).mp (nodeArg j a s)) i r
        · split
          · exact Or.inr rfl
          · exact Or.inl rfl
      · exact Or.inr rfl

theorem noExZero (i r : Q B) : ¬Ex i 0 r := by
  unfold Ex; rw [←zeroExact B,exposeZero,zeroExact]
  exact Ne.symm (S_ne_zero _)

theorem exNode (i j a t r : Q B) :
    Ex i (node j a t) r ↔ Ex i t r ∨ (tagBefore i j ∧ Ex i a r) ∨
      (¬tagBefore i j ∧ pairN j a=r) := by
  unfold Ex
  rw [exposeNode,zeroExact,oneExact]
  rcases exBit t i r with h|h
  · rw [h]
    simp only [Ne.symm (S_ne_zero (0 : Q B)),false_or]
    by_cases g : tagBefore i j <;> by_cases e : pairN j a=r <;>
      simp [g,e,Ne.symm (S_ne_zero (0 : Q B))]
  · rw [h]; simp [S_ne_zero]

theorem tagTop (i : Q B) : ¬tagBefore 0 i := by
  by_cases h : i=0
  · subst i; exact tagIrrefl _
  · intro g; exact tagIrrefl _ (tagTrans g (TagLaws.top i h))

def Children (p r : Q B) := Ex 0 (arg p) r
def Earg (i r p : Q B) := Ex i (arg p) r
def E (i r p : Q B) := if tagBefore i (idx p) then Earg i r p else r=p

def PLegal (p : Q B) := Legal (arg p) ∧ O (idx p) (arg p) ∧ tagAdmitted (idx p)
def PBefore (p q : Q B) := tagBefore (idx p) (idx q) ∨
  (idx p=idx q ∧ Less (arg p) (arg q))

theorem plSeen {Y : Type} {a : Y→Assign.Map} {p : Y→Q B}
    (hr : Rich a) (pt : Term a p) : Form B.table a (fun y=>PLegal (p y)) :=
  Form.conj (legalSeen hr (Term.one Aperture.Code.second pt))
    (Form.conj (oSeen hr (Term.one Aperture.Code.first pt) (Term.one Aperture.Code.second pt)) (admittedSeen hr (Term.one Aperture.Code.first pt)))

theorem pbSeen {Y : Type} {a : Y→Assign.Map} {p q : Y→Q B}
    (hr : Rich a) (pt : Term a p) (qt : Term a q) : Form B.table a (fun y=>PBefore (p y) (q y)) :=
  Form.disj (tagSeen hr (Term.one Aperture.Code.first pt) (Term.one Aperture.Code.first qt))
    (Form.conj (same (Term.one Aperture.Code.first pt) (Term.one Aperture.Code.first qt))
      (lessSeen hr (Term.one Aperture.Code.second pt) (Term.one Aperture.Code.second qt)))

theorem eSeen {Y : Type} {a : Y→Assign.Map} {i r p : Y→Q B}
    (hr : Rich a) (it : Term a i) (rt : Term a r) (pt : Term a p) :
    Form B.table a (fun y=>E (i y) (r y) (p y)) := by
  have v := tagSeen hr it (Term.one Aperture.Code.first pt)
  have e := exSeen hr it (Term.one Aperture.Code.second pt) rt
  have eq := same rt pt
  exact (Form.disj (Form.conj v e) (Form.conj v.neg eq)).iffOf fun y=>by
    change (tagBefore (i y) (idx (p y)) ∧ Ex (i y) (arg (p y)) (r y) ∨
      ¬tagBefore (i y) (idx (p y)) ∧ r y=p y) ↔ E (i y) (r y) (p y)
    unfold E Earg
    by_cases h : tagBefore (i y) (idx (p y)) <;> simp [h]

theorem exBound : ∀ t i r : Q B, Ex i t r → r < t := by
  apply strongInduction (P:=fun t=>∀ i r, Ex i t r → r < t)
  · apply allQ; apply allQ
    have t := (Term.here B base).old (s:=.nat) |>.old (s:=.nat)
    have i := (Term.here B (ext .nat base)).old (s:=.nat)
    have r := Term.here B (ext .nat (ext .nat base))
    have hr := ((root.next .nat).next .nat).next .nat
    exact Form.arr (exSeen hr i t r) (seenLt r t)
  · intro t ih i r h
    rcases rawCases t with e|⟨j,a,s,e⟩
    · rw [e,zeroExact] at h
      exact False.elim (noExZero _ _ h)
    · subst t
      have ha := (packedLT _ _).mp (nodeArg j a s)
      have hs := (packedLT _ _).mp (nodeTail j a s)
      rcases (exNode _ _ _ _ _).mp h with h|⟨_,h⟩|⟨_,e⟩
      · exact Numerics.lt_trans (ih s hs i r h) hs
      · exact Numerics.lt_trans (ih a ha i r h) ha
      · subst r
        apply (packedLT _ _).mp
        unfold node
        apply Aperture.PRA.Packed.leSucc
        unfold Aperture.PRA.Packed.pairN
        exact Aperture.PRA.Packed.leTrans
          (Aperture.PRA.Packed.leAddRight (Aperture.PRA.Packed.triMono (Aperture.PRA.Packed.leAddLeft j (Aperture.PRA.Packed.fstSmall a s))) a)
          (Aperture.PRA.Packed.leAddLeft _ (Aperture.PRA.Packed.fstSmall a s))

theorem eargSub (i r p : Q B) (h : Earg i r p) : r < p := by
  have hlt := exBound (arg p) i r h
  have le : arg p≤p := by
    apply (packedLE _ _).mp
    conv_rhs => rw [←Aperture.PRA.Packed.decodePair p]
    exact Aperture.PRA.Packed.sndSmall _ _
  exact lt_le_trans hlt le

#print axioms exBound
#print axioms eargSub
end
end ClassicalBuchholz.GeneralObject.Exposure

namespace ClassicalBuchholz.GeneralObject.Exposure
open Z3Source Z3Source.Diagram
open Aperture.Bridge Aperture.Formula Aperture.Names Aperture.Names.Mixed
open Aperture.Names.Mixed.Numerics
open FiniteOrderAnalysis.HenkinPRAModel
open ClassicalBuchholz.GeneralNumeric.ModelSyntax
open ClassicalBuchholz.GeneralObject.Compare
open ClassicalBuchholz.GeneralObject.Generators
open ClassicalBuchholz.GeneralObject.Legality
open scoped Aperture.PRA.Packed
noncomputable section
variable {B : Base} [TagInput (Q B)] [TagLaws B]
local notation "pairN" => Aperture.PRA.Packed.pairN
local notation "idx" => Aperture.PRA.Packed.F
local notation "arg" => Aperture.PRA.Packed.G

theorem childrenNode (j a s r : Q B) :
    Ex 0 (node j a s) r ↔ Ex 0 s r ∨ pairN j a=r := by
  rw [exNode]
  simp [tagTop]

theorem exposedChildren : ∀ t i r : Q B, Ex i t r ↔ ∃ c, Ex 0 t c ∧ E i r c := by
  apply strongInduction (P:=fun t=>∀ i r,Ex i t r ↔ ∃ c,Ex 0 t c ∧ E i r c)
  · apply allQ; apply allQ
    have t := (Term.here B base).old (s:=.nat) |>.old (s:=.nat)
    have i := (Term.here B (ext .nat base)).old (s:=.nat)
    have r := Term.here B (ext .nat (ext .nat base))
    have hr := ((root.next .nat).next .nat).next .nat
    have l := exSeen hr i t r
    have rr : Form B.table (ext .nat (ext .nat (ext .nat base))) (fun y=>∃ c,Ex 0 (lit B y.2.2.1) c ∧ E (lit B y.2.1) (lit B y.1) c) := by
      apply someQ
      have c := Term.here B (ext .nat (ext .nat (ext .nat base)))
      exact Form.conj (exSeen (hr.next .nat) (Term.fixed (hr.next .nat) 0) t.old c)
        (eSeen (hr.next .nat) i.old r.old c)
    exact (Form.conj (Form.arr l rr) (Form.arr rr l)).iffOf fun _=>⟨fun h=>⟨h.1,h.2⟩,fun h=>⟨h.mp,h.mpr⟩⟩
  · intro t ih i r
    rcases rawCases t with e|⟨j,a,s,e⟩
    · rw [e,zeroExact]
      exact ⟨fun h=>False.elim (noExZero _ _ h),fun ⟨c,h,_⟩=>False.elim (noExZero _ _ h)⟩
    · subst t
      have hs := (packedLT _ _).mp (nodeTail j a s)
      rw [exNode]
      constructor
      · rintro (h|⟨hij,h⟩|⟨hij,e⟩)
        · obtain ⟨c,hc,he⟩ := (ih s hs i r).mp h
          exact ⟨c,(childrenNode _ _ _ _).mpr (Or.inl hc),he⟩
        · refine ⟨pairN j a,(childrenNode _ _ _ _).mpr (Or.inr rfl),?_⟩
          unfold E Earg
          rw [Aperture.PRA.Packed.fstPair,Aperture.PRA.Packed.sndPair,ite_eq_left hij]
          exact h
        · refine ⟨pairN j a,(childrenNode _ _ _ _).mpr (Or.inr rfl),?_⟩
          unfold E Earg
          rw [Aperture.PRA.Packed.fstPair,ite_eq_right hij]
          exact e.symm
      · rintro ⟨c,hc,he⟩
        rcases (childrenNode _ _ _ _).mp hc with hc|hc
        · exact Or.inl ((ih s hs i r).mpr ⟨c,hc,he⟩)
        · subst c
          unfold E Earg at he
          rw [Aperture.PRA.Packed.fstPair,Aperture.PRA.Packed.sndPair] at he
          by_cases h : tagBefore i j
          · exact Or.inr (Or.inl ⟨h,by rwa [ite_eq_left h] at he⟩)
          · exact Or.inr (Or.inr ⟨h,(by rwa [ite_eq_right h] at he : r=pairN j a).symm⟩)

theorem exLegal : ∀ t i r : Q B, Legal t → Ex i t r →
    PLegal r ∧ (tagBefore (idx r) i ∨ idx r=i) := by
  apply strongInduction (P:=fun t=>∀ i r,Legal t → Ex i t r → PLegal r ∧ (tagBefore (idx r) i ∨ idx r=i))
  · apply allQ; apply allQ
    have t := (Term.here B base).old (s:=.nat) |>.old (s:=.nat)
    have i := (Term.here B (ext .nat base)).old (s:=.nat)
    have r := Term.here B (ext .nat (ext .nat base))
    have hr := ((root.next .nat).next .nat).next .nat
    exact Form.arr (legalSeen hr t) (Form.arr (exSeen hr i t r) (Form.conj (plSeen hr r)
      (Form.disj (tagSeen hr (Term.one Aperture.Code.first r) i) (same (Term.one Aperture.Code.first r) i))))
  · intro t ih i r ht h
    rcases rawCases t with e|⟨j,a,s,e⟩
    · rw [e,zeroExact] at h
      exact False.elim (noExZero _ _ h)
    · subst t
      have ha := (packedLT _ _).mp (nodeArg j a s)
      have hs := (packedLT _ _).mp (nodeTail j a s)
      obtain ⟨la,ls,oa,_,hvalid⟩ := (legalNodeIff _ _ _).mp ht
      rcases (exNode _ _ _ _ _).mp h with h|⟨_,h⟩|⟨hij,e⟩
      · exact ih s hs i r ls h
      · exact ih a ha i r la h
      · subst r
        unfold PLegal
        rw [Aperture.PRA.Packed.fstPair,Aperture.PRA.Packed.sndPair]
        refine ⟨⟨la,oa,hvalid⟩,?_⟩
        rcases tagTri j i with ⟨e,_,_⟩|⟨hj,_⟩|⟨_,hj⟩
        · exact Or.inr e
        · exact Or.inl hj
        · exact False.elim (hij hj)

theorem exposeCompose : ∀ t i j r z : Q B,
    (tagBefore i j ∨ i=j) → Ex j t r → E i z r → Ex i t z := by
  apply strongInduction (P:=fun t=>∀ i j r z,(tagBefore i j ∨ i=j) → Ex j t r → E i z r → Ex i t z)
  · apply allQ; apply allQ; apply allQ; apply allQ
    have t := (Term.here B base).old (s:=.nat) |>.old (s:=.nat) |>.old (s:=.nat) |>.old (s:=.nat)
    have i := (Term.here B (ext .nat base)).old (s:=.nat) |>.old (s:=.nat) |>.old (s:=.nat)
    have j := (Term.here B (ext .nat (ext .nat base))).old (s:=.nat) |>.old (s:=.nat)
    have r := (Term.here B (ext .nat (ext .nat (ext .nat base)))).old (s:=.nat)
    have z := Term.here B (ext .nat (ext .nat (ext .nat (ext .nat base))))
    have hr := ((((root.next .nat).next .nat).next .nat).next .nat).next .nat
    exact Form.arr (Form.disj (tagSeen hr i j) (same i j)) (Form.arr (exSeen hr j t r)
      (Form.arr (eSeen hr i z r) (exSeen hr i t z)))
  · intro t ih i j r z h hr he
    rcases rawCases t with e|⟨k,a,s,e⟩
    · rw [e,zeroExact] at hr
      exact False.elim (noExZero _ _ hr)
    · subst t
      have ha := (packedLT _ _).mp (nodeArg k a s)
      have hs := (packedLT _ _).mp (nodeTail k a s)
      apply (exNode _ _ _ _ _).mpr
      rcases (exNode _ _ _ _ _).mp hr with hr|⟨hjk,hr⟩|⟨_,e⟩
      · exact Or.inl (ih s hs i j r z h hr he)
      · have hik : tagBefore i k := h.elim (fun h=>tagTrans h hjk) (fun h=>h ▸ hjk)
        exact Or.inr (Or.inl ⟨hik,ih a ha i j r z h hr he⟩)
      · subst r
        unfold E Earg at he
        rw [Aperture.PRA.Packed.fstPair,Aperture.PRA.Packed.sndPair] at he
        by_cases h : tagBefore i k
        · exact Or.inr (Or.inl ⟨h,by rwa [ite_eq_left h] at he⟩)
        · exact Or.inr (Or.inr ⟨h,(by rwa [ite_eq_right h] at he : z=pairN k a).symm⟩)

theorem exFirst : ∀ t i r : Q B, Ex i t r → idx r=i → F i t (arg r) := by
  apply strongInduction (P:=fun t=>∀ i r, Ex i t r → idx r=i → F i t (arg r))
  · apply allQ; apply allQ
    have t := (Term.here B base).old (s:=.nat) |>.old (s:=.nat)
    have i := (Term.here B (ext .nat base)).old (s:=.nat)
    have r := Term.here B (ext .nat (ext .nat base))
    have hr := ((root.next .nat).next .nat).next .nat
    exact Form.arr (exSeen hr i t r) (Form.arr (same (Term.one Aperture.Code.first r) i)
      (fSeen hr i t (Term.one Aperture.Code.second r)))
  · intro t ih i r hr he
    rcases rawCases t with e|⟨j,a,s,e⟩
    · rw [e,zeroExact] at hr
      exact False.elim (noExZero _ _ hr)
    · subst t
      have ha := (packedLT _ _).mp (nodeArg j a s)
      have hs := (packedLT _ _).mp (nodeTail j a s)
      apply (fNode _ _ _ _ _).mpr
      rcases (exNode _ _ _ _ _).mp hr with hr|⟨hij,hr⟩|⟨_,e⟩
      · exact Or.inl (ih s hs i r hr he)
      · exact Or.inr (Or.inr ⟨hij,ih a ha i r hr he⟩)
      · subst r
        rw [Aperture.PRA.Packed.fstPair] at he
        rw [Aperture.PRA.Packed.sndPair]
        exact Or.inr (Or.inl ⟨he,rfl⟩)

theorem eBefore (r t : Q B) (ht : PLegal t) (h : Earg (idx t) r t) : PBefore r t := by
  have l := exLegal (arg t) (idx t) r ht.1 h
  rcases l.2 with hlt|e
  · exact Or.inl hlt
  · exact Or.inr ⟨e,(oExact _ _).mp ht.2.1 _ (fSubset _ _ _ (exFirst _ _ _ h e))⟩

theorem retagLegal (t i : Q B) (h : PLegal t) (hv : tagAdmitted i) (hi : tagBefore (idx t) i ∨ idx t=i) :
    PLegal (pairN i (arg t)) := by
  unfold PLegal
  rw [Aperture.PRA.Packed.fstPair,Aperture.PRA.Packed.sndPair]
  refine ⟨h.1,(oExact _ _).mpr ?_,hv⟩
  intro u hu
  exact (oExact _ _).mp h.2.1 u (gMono _ _ _ _ (hi.elim Or.inr Or.inl) hu)

#print axioms exposedChildren
#print axioms exLegal
#print axioms exposeCompose
#print axioms eBefore
#print axioms retagLegal
end
end ClassicalBuchholz.GeneralObject.Exposure
