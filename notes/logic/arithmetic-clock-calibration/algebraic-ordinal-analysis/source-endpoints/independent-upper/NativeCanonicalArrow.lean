import NativeTmSubSound
namespace NativeLongAsk.FinitePlan.Numeric
open Aperture.PRA Aperture.Bridge Aperture.Code
variable {X : Type} [Ops X] [Aperture.PRA.Model X]

def betaCase (k : Nat) : LCase := RC
  [opEq 7,.eq sL zeroL,tagEq aL 2,tagEq (.left aL) 1,.eq dL zeroL,tagEq (.right aL) k]
  [tmSu (.right aL) (.right (.left aL)) bL zeroL zeroL]

theorem betaGuard (t u f a : X) (k : Nat) (ht : AppShape t f a) (hf : tagN f = lit 1) (ha : tagN a = lit k) :
    (∀ g ∈ (betaCase k).guards, LG.holdsModel (taskN 7 t u Z Z) g) ∧
      (∀ es ∈ (betaCase k).children, packN (es.map (fun e => at1 e.compile (taskN 7 t u Z Z))) = taskN 3 (l (r f)) u a Z) := by
  unfold AppShape at ht
  refine ⟨?_,?_⟩
  · intro g hg
    simp [betaCase,RC] at hg
    rcases hg with rfl|rfl|rfl|rfl|rfl|rfl
    all_goals task_guards
    all_goals first | rfl | exact ht.1 | rw [ht.2.1]; exact hf | rw [ht.2.2]; exact ha
  · intro es he
    simp [betaCase,RC] at he
    subst es
    simp only [tmSu,mk,List.map_cons,List.map_nil]
    task_guards
    rw [ht.2.1,ht.2.2]
    rfl

end NativeLongAsk.FinitePlan.Numeric
namespace NativeLongAsk.FinitePlan.Numeric
open Z3Source Z3Source.Diagram
open Aperture.Names Aperture.Names.Mixed Aperture.Names.Mixed.Numerics
open Aperture.Bridge Aperture.Code Aperture.Formula
noncomputable section
variable {B : Base}

theorem taskBeta (t u f a : Q B) (ht : AppShape t f a)
    (hf : tagN f = Aperture.PRA.lit 1) (ha : ValueN a) (hs : SubTask a (l (r f)) u) :
    TaskStep t u := by
  obtain ⟨k,hk,ha⟩ : ∃ k : Nat, (k=1 ∨ k=3) ∧ tagN a = Aperture.PRA.lit k :=
    ha.elim (fun h => ⟨1,.inl rfl,h⟩) (fun h => ⟨3,.inr rfl,h⟩)
  have mem : betaCase k ∈ relGroup 7 := by
    rcases hk with rfl|rfl <;> simp [betaCase,relGroup,stepCases]
  obtain ⟨hg,hc⟩ := betaGuard t u f a k ht hf ha
  refine ⟨Aperture.PRA.Z,Aperture.PRA.Z,taskRule _ (betaCase k) (groupCase 7 (by simp) _ mem) hg ?_⟩
  intro es he
  unfold childN; rw [hc es he]; exact hs

theorem canonAppIn (t f a : Q B) (hc : Canon .term t) (h : AppShape t f a) :
    Canon .term f ∧ Canon .term a := by
  obtain ⟨hf,ha,_⟩ := canonAppFields t hc h.1
  rw [h.2.1] at hf
  rw [h.2.2] at ha
  exact ⟨hf,ha⟩

def AppliedC (D : Nat) (f a : Q B) :=
  ∀ t, Canon .term t → AppShape t f a → CComp D t

theorem witnessAppliedC {Y : Type} {a : Y → Assign.Map} {D : Y → Nat} {f x : Y → Q B}
    (rich : Rich a) (d : Atom a (.set .nat) D) (tf : Term a f) (tx : Term a x) :
    Form B.table a (fun y => AppliedC (D y) (f y) (x y)) := by
  apply allQ
  apply Form.arr
  · exact witnessCanon (fun t n => (rich t n).old) .term (Term.here B _)
  · apply Form.arr
    · exact witnessAppShape (fun t n => (rich t n).old) (Term.here B _) tf.old tx.old
    · exact witnessRelComp (canonicalCompRelation B) (fun t n => (rich t n).old) d.old (Term.here B _)

def ArrC (C D : Nat) (f : Q B) :=
    CValue f ∧ ∀ x, CValue x → setMem B C x → AppliedC D f x

theorem witnessArrC {Y : Type} {a : Y → Assign.Map}
    {C D : Y → Nat} {f : Y → Q B}
    (rich : Rich a) (c : Atom a (.set .nat) C) (d : Atom a (.set .nat) D) (u : Term a f) :
    Form B.table a (fun y => ArrC (C y) (D y) (f y)) := by
  apply Form.conj
  · exact (canonicalCompRelation B).valueWitness rich u
  · apply allQ
    apply Form.arr
    · exact (canonicalCompRelation B).valueWitness (fun t n => (rich t n).old) (Term.here B _)
    · apply Form.arr
      · exact witnessMemberVar (Term.here B _) c.old
      · exact witnessAppliedC (fun t n => (rich t n).old) d.old u.old (Term.here B _)

theorem arrCandidateC (C D : Nat) : ∃ E : Nat, ∀ f : Q B, setMem B E f ↔ ArrC C D f := by
  have p : Predicate B (ArrC C D) :=
    witnessArrC (root.next _) ((Atom.fixed (.set .nat) C).old) ((Atom.fixed (.set .nat) D).old) (Term.here B _)
  obtain ⟨E,hE⟩ := p.comprehension B.enough
  exact ⟨E,fun f => by unfold setMem; simpa only [lit_raw] using hE (raw f)⟩

theorem compAppCanonical (C D E : Nat)
    (hE : ∀ f : Q B, setMem B E f ↔ ArrC C D f)
    (f x : Q B) (hf : CComp E f) (hx : CComp C x) :
    AppliedC D f x := by
  apply relCompInduct (canonicalCompRelation B) E (fun f : Q B => AppliedC D f x) _ _ _ f hf
  · exact witnessAppliedC (root.next _) (Atom.fixed (.set .nat) D).old (Term.here B _)
      (Term.fixed (root.next _) x)
  · intro f hv hm
    have ha := (hE f).mp hm
    apply relCompInduct (canonicalCompRelation B) C (fun a : Q B => AppliedC D f a) _ _ _ x hx
    · exact witnessAppliedC (root.next _) (Atom.fixed (.set .nat) D).old (Term.fixed (root.next _) f)
        (Term.here B _)
    · intro a hav ham
      exact ha.2 a hav ham
    · intro a hsteps ih t hct ht
      obtain ⟨b,hb⟩ := hsteps
      have hnv : ¬ ValueN a := fun hv => valueNoTaskStep a hv b hb.2.2
      apply relCompStep (canonicalCompRelation B) D t
      · exact ⟨appN f b,hct,canonTermApp _ _ hv.1 hb.2.1,taskAppR t _ f a b hv.2 ht (appShape _ _) hb.2.2⟩
      · intro u hu
        rcases appTaskCases t f a u ht hu.2.2 with ⟨_,hav,_⟩|⟨g,hg,_⟩|⟨_,b,hb,hshape⟩
        · exact False.elim (hnv hav)
        · exact False.elim (valueNoTaskStep f hv.2 g hg)
        · exact ih b ⟨(canonAppIn t f a hct ht).2,(canonAppIn u f b hu.2.1 hshape).2,hb⟩ u hu.2.1 hshape
  · intro f hsteps ih t hct ht
    obtain ⟨g,hg⟩ := hsteps
    have hv : ¬ ValueN f := fun he => valueNoTaskStep f he g hg.2.2
    apply relCompStep (canonicalCompRelation B) D t
    · exact ⟨appN g x,hct,canonTermApp _ _ hg.2.1 (ccompCanon C x hx),taskAppL t _ f g x ht (appShape _ _) hg.2.2⟩
    · intro u hu
      rcases appTaskCases t f x u ht hu.2.2 with ⟨hf,_,_⟩|⟨g,hg,hshape⟩|⟨hval,_⟩
      · exact False.elim (hv (.inl hf))
      · exact ih g ⟨(canonAppIn t f x hct ht).1,(canonAppIn u g x hu.2.1 hshape).1,hg⟩ u hu.2.1 hshape
      · exact False.elim (hv hval)

theorem compLamCanonical (C D E : Nat)
    (hE : ∀ f : Q B, setMem B E f ↔ ArrC C D f)
    (f : Q B) (hc : Canon .term f) (hf : tagN f = Aperture.PRA.lit 1)
    (hbody : ∀ a u : Q B, CValue a → setMem B C a → Canon .term u →
      SubTask a (l (r f)) u → CComp D u) : CComp E f := by
  have fv : CValue f := ⟨hc,.inl hf⟩
  apply relCompValue (canonicalCompRelation B) E f fv
  apply (hE f).mpr
  refine ⟨fv,?_⟩
  intro a ha hca t hct ht
  obtain ⟨u,hu,hsub⟩ := tmSubTotal a (l (r f)) ha.1 (canonLamFields f hc hf).2.1 Aperture.PRA.Z Aperture.PRA.Z
  apply relCompStep (canonicalCompRelation B) D t
  · exact ⟨u,hct,hu,taskBeta t u f a ht hf ha.2 hsub⟩
  · intro u hu
    rcases appTaskCases t f a u ht hu.2.2 with ⟨_,_,hsub⟩|⟨g,hg,_⟩|⟨_,b,hb,_⟩
    · exact hbody a u ha hca hu.2.1 hsub
    · exact False.elim (valueNoTaskStep f fv.2 g hg)
    · exact False.elim (valueNoTaskStep a ha.2 b hb)

theorem compIdentityCanonical (C E : Nat)
    (hE : ∀ f : Q B, setMem B E f ↔ ArrC C C f)
    (a : Q B) (ha : Canon .ty a) :
    CComp E (ctor2 a (varN Aperture.PRA.Z) 1) := by
  apply compLamCanonical C C E hE _ (canonTermLam _ _ ha (canonTermVar _)) (ctor2Tag _ _ _) 
  intro x u hx hcx hu hs
  rw [ctor2Right] at hs
  have eq := identitySubCanonical x u hx.1 hu hs
  rw [← eq]
  exact relCompValue (canonicalCompRelation B) C x hx hcx

#print axioms compAppCanonical
#print axioms compLamCanonical
#print axioms compIdentityCanonical
end
end NativeLongAsk.FinitePlan.Numeric
