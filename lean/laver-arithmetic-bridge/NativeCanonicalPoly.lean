import NativeTmTySub
namespace NativeLongAsk.FinitePlan.Numeric
open Aperture.PRA Aperture.Bridge Aperture.Code
variable {X : Type} [Ops X] [Aperture.PRA.Model X]

def SpecShape (t f a : X) := tagN t = lit 4 ∧ l t = f ∧ l (r t) = a

theorem specShape (f a : X) : SpecShape (ctor2 f a 4) f a :=
  ⟨ctor2Tag _ _ _,ctor2Left _ _ _,ctor2Right _ _ _⟩

def typeBetaCase : LCase := RC [opEq 7,.eq sL (n 2),tagEq aL 4,tagEq (.left aL) 3,.eq dL zeroL]
  [tmTySu (.right aL) (.right (.left aL)) bL zeroL]
def specContextCase : LCase := RC
  [opEq 7,.ne sL zeroL,.ne sL (n 2),tagEq sL 5,tagEq aL 4,tagEq bL 4,.eq (.right aL) (.right bL)]
  [stepT (.left sL) (.left aL) (.left bL) dL]

theorem typeBetaGuard (t u f a : X) (ht : SpecShape t f a) (hf : tagN f = lit 3) :
    (∀ g ∈ typeBetaCase.guards, LG.holdsModel (taskN 7 t u (lit 2) Z) g) ∧
      (∀ es ∈ typeBetaCase.children, packN (es.map (fun e => at1 e.compile (taskN 7 t u (lit 2) Z))) =
        task8 4 (l (r f)) u a Z Z Z Z) := by
  unfold SpecShape at ht
  refine ⟨?_,?_⟩
  · intro g hg
    simp [typeBetaCase,RC] at hg
    rcases hg with rfl|rfl|rfl|rfl|rfl
    all_goals task_guards
    all_goals first | rfl | exact ht.1 | rw [ht.2.1]; exact hf
  · intro es he
    simp [typeBetaCase,RC] at he
    subst es
    simp only [tmTySu,mk,List.map_cons,List.map_nil]
    task_guards
    rw [ht.2.1,ht.2.2]
    rfl

theorem specContextGuard (t u f g a s d : X) (ht : SpecShape t f a) (hu : SpecShape u g a) :
    (∀ h ∈ specContextCase.guards, LG.holdsModel (taskN 7 t u (wrapped s 5) d) h) ∧
    (∀ es ∈ specContextCase.children, packN (es.map (fun e => at1 e.compile (taskN 7 t u (wrapped s 5) d))) =
      taskN 7 f g s d) := by
  unfold SpecShape at ht hu
  refine ⟨?_,?_⟩
  · intro h hh
    simp only [specContextCase,RC,List.mem_cons,List.not_mem_nil,or_false] at hh
    rcases hh with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals task_guards
    all_goals first | rfl | exact wrapNonzero _ _ | exact wrapNotTwo _ _ | exact wrapTag _ _ | exact ht.1 | exact hu.1 | exact ht.2.2.trans hu.2.2.symm
  · intro es he
    simp [specContextCase,RC] at he
    subst es
    simp only [stepT,mk,List.map_cons,List.map_nil]
    task_guards
    rw [wrapLeft,ht.2.1,hu.2.1]; rfl

theorem specCaseGeneric (R : X → Prop) (t f a u s d : X) (ht : SpecShape t f a)
    (c : LCase) (hc : c ∈ stepCases)
    (hg : ∀ g ∈ c.guards, LG.holdsModel (taskN 7 t u s d) g)
    (he : ∀ es ∈ c.children, R (packN (es.map (fun e => at1 e.compile (taskN 7 t u s d))))) :
    (tagN f = lit 3 ∧ R (task8 4 (l (r f)) u a Z Z Z Z)) ∨
      (∃ g s d, R (taskN 7 f g s d) ∧ SpecShape u g a) := by
  unfold SpecShape at ht
  simp [stepCases] at hc
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals simp only [RC,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp] at hg
  all_goals task_guards
  all_goals try
    have ht' : tagN t = lit 2 := by first | exact hg.2.2.1 | exact hg.2.2.2.2.1
    rw [ht.1] at ht'
    have eq := litInj ht'
    omega
  all_goals try
    have ht' : tagN t = lit 5 := hg.2.2.2.2.1
    rw [ht.1] at ht'
    have eq := litInj ht'
    omega
  · have h1 := he _ List.mem_cons_self
    simp only [tmTySu,mk,List.map_cons,List.map_nil] at h1
    task_guards
    rw [ht.2.1,ht.2.2] at h1
    rw [ht.2.1] at hg
    exact .inl ⟨hg.2.2.2.1,h1⟩
  · have h1 := he _ List.mem_cons_self
    simp only [stepT,mk,List.map_cons,List.map_nil] at h1
    task_guards
    have harg := hg.2.2.2.2.2.2 _ rfl
    task_guards
    rw [ht.2.1] at h1
    rw [ht.2.2] at harg
    exact .inr ⟨l u,l s,d,h1,hg.2.2.2.2.2.1,rfl,harg.symm⟩

end NativeLongAsk.FinitePlan.Numeric
namespace NativeLongAsk.FinitePlan.Numeric
open Z3Source Z3Source.Diagram
open Aperture.Names Aperture.Names.Mixed Aperture.Names.Mixed.Numerics
open Aperture.Bridge Aperture.Code Aperture.Formula
noncomputable section
variable {B : Base}

theorem taskTypeBeta (t u f a : Q B) (ht : SpecShape t f a)
    (hf : tagN f = Aperture.PRA.lit 3) (h : TmTySubN a (l (r f)) u Aperture.PRA.Z) : TaskStep t u := by
  obtain ⟨hg,hc⟩ := typeBetaGuard t u f a ht hf
  refine ⟨Aperture.PRA.lit 2,Aperture.PRA.Z,taskRule _ typeBetaCase (groupCase 7 (by simp) _ (by simp [typeBetaCase,relGroup,stepCases])) hg ?_⟩
  intro es he; unfold childN; rw [hc es he]; exact h

theorem taskSpecContext (t u f g a : Q B) (ht : SpecShape t f a) (hu : SpecShape u g a)
    (h : TaskStep f g) : TaskStep t u := by
  obtain ⟨s,d,h⟩ := h
  obtain ⟨hg,hc⟩ := specContextGuard t u f g a s d ht hu
  refine ⟨wrapped s 5,d,taskRule _ specContextCase (groupCase 7 (by simp) _ (by simp [specContextCase,relGroup,stepCases,tagEq])) hg ?_⟩
  intro es he; unfold childN; rw [hc es he]; exact h

theorem specTaskCases (t f a u : Q B) (ht : SpecShape t f a) (h : TaskStep t u) :
    (tagN f = Aperture.PRA.lit 3 ∧ TmTySubN a (l (r f)) u Aperture.PRA.Z) ∨
      ∃ g, TaskStep f g ∧ SpecShape u g a := by
  obtain ⟨s,d,h⟩ := h
  obtain ⟨c,hc,hg,he⟩ := taskStepInvert _ _ _ _ h
  rcases specCaseGeneric (TaskValid (B:=B)) t f a u s d ht c hc hg he with h|⟨g,s,d,h,shape⟩
  · exact .inl h
  · exact .inr ⟨g,⟨s,d,h⟩,shape⟩

theorem witnessSpecShape {Y : Type} {a : Y → Assign.Map} {t f x : Y → Q B}
    (rich : Rich a) (tt : Term a t) (tf : Term a f) (tx : Term a x) :
    Form B.table a (fun y => SpecShape (t y) (f y) (x y)) :=
  Form.conj (same (termPRA1 (tagPR (.proj 0)) tt) (Term.fixed rich (Aperture.PRA.lit 4)))
    (Form.conj (same (termPRA1 leftPR tt) tf) (same (termPRA1 leftPR (termPRA1 rightPR tt)) tx))

def SpecAppliedC (D : Nat) (f a : Q B) :=
  ∀ t, Canon .term t → SpecShape t f a → CComp D t

theorem witnessSpecAppliedC {Y : Type} {a : Y → Assign.Map} {D : Y → Nat} {f x : Y → Q B}
    (rich : Rich a) (d : Atom a (.set .nat) D) (tf : Term a f) (tx : Term a x) :
    Form B.table a (fun y => SpecAppliedC (D y) (f y) (x y)) := by
  apply allQ
  apply Form.arr
  · exact witnessCanon (fun t n => (rich t n).old) .term (Term.here B _)
  · apply Form.arr
    · exact witnessSpecShape (fun t n => (rich t n).old) (Term.here B _) tf.old tx.old
    · exact witnessRelComp (canonicalCompRelation B) (fun t n => (rich t n).old) d.old (Term.here B _)

theorem compSpecCanonical (D E : Nat) (f a : Q B) (ha : Canon .ty a)
    (hv : ∀ f, CValue f → setMem B E f → SpecAppliedC D f a) (hf : CComp E f) :
    SpecAppliedC D f a := by
  apply relCompInduct (canonicalCompRelation B) E (fun f : Q B => SpecAppliedC D f a) _ hv _ f hf
  · exact witnessSpecAppliedC (root.next _) (Atom.fixed (.set .nat) D).old (Term.here B _) (Term.fixed (root.next _) a)
  · intro f hs ih t hct ht
    obtain ⟨g,hg⟩ := hs
    have hnv : ¬ ValueN f := fun he => valueNoTaskStep f he g hg.2.2
    apply relCompStep (canonicalCompRelation B) D t
    · exact ⟨ctor2 g a 4,hct,canonTermSpec _ _ hg.2.1 ha,taskSpecContext t _ f g a ht (specShape _ _) hg.2.2⟩
    · intro u hu
      rcases specTaskCases t f a u ht hu.2.2 with ⟨hf,_⟩|⟨g,hg,hshape⟩
      · exact False.elim (hnv (.inr hf))
      · have hc := (canonSpecFields t hct ht.1).1
        have hd := (canonSpecFields u hu.2.1 hshape.1).1
        rw [ht.2.1] at hc
        rw [hshape.2.1] at hd
        exact ih g ⟨hc,hd,hg⟩ u hu.2.1 hshape

/-- The canonical type abstraction rule for an arbitrary family of
output candidates indexed by the supplied canonical type code. -/
theorem compGenCanonical (D : Nat) (f a : Q B)
    (hcf : Canon .term f) (hf : tagN f = Aperture.PRA.lit 3) (ha : Canon .ty a)
    (hbody : ∀ u, Canon .term u → TmTySubN a (l (r f)) u Aperture.PRA.Z → CComp D u) :
    SpecAppliedC D f a := by
  intro t hct ht
  obtain ⟨u,hu,hsub⟩ := tmTySubTotal a (l (r f)) ha (canonGenFields f hcf hf).2.1 Aperture.PRA.Z
  apply relCompStep (canonicalCompRelation B) D t
  · exact ⟨u,hct,hu,taskTypeBeta t u f a ht hf hsub⟩
  · intro u hu
    rcases specTaskCases t f a u ht hu.2.2 with ⟨_,hsub⟩|⟨g,hg,_⟩
    · exact hbody u hu.2.1 hsub
    · exact False.elim (valueNoTaskStep f (.inr hf) g hg)

/-- A higher-sort semantic family may quantify over *any* admitted
sort, not just sets of naturals. Its relation is required to have one
uniform original-source formula witness under all substitutions. -/
structure PolyFamily (B : Base) (s : SortTy) where
  rel : Q B → Ob s → Nat → Prop
  witness : ∀ {Y : Type} {a : Y → Assign.Map} {x : Y → Q B} {C : Y → Ob s} {D : Y → Nat},
    Rich a → Term a x → Atom a s C → Atom a (.set .nat) D →
      Form B.table a (fun y => rel (x y) (C y) (D y))

def PolyC {s : SortTy} (F : PolyFamily B s) (f : Q B) :=
  CValue f ∧ ∀ a : Q B, Canon .ty a → ∀ C : Ob s, ∀ D : Nat, F.rel a C D → SpecAppliedC D f a

theorem witnessPolyC {s : SortTy} (F : PolyFamily B s) (hs : s.level < B.level)
    {Y : Type} {a : Y → Assign.Map} {f : Y → Q B} (rich : Rich a) (tf : Term a f) :
    Form B.table a (fun y => PolyC F (f y)) := by
  apply Form.conj
  · exact (canonicalCompRelation B).valueWitness rich tf
  · apply allQ
    apply Form.arr
    · exact witnessCanon (fun t n => (rich t n).old) .ty (Term.here B _)
    · apply Form.every hs
      apply Form.every (s := .set .nat) B.enough
      apply Form.arr
      · exact F.witness (fun t n => (rich t n).old.old.old) (Term.here B a).old.old
          (Atom.fresh s (ext .nat a)).old (Atom.fresh (.set .nat) _)
      · exact witnessSpecAppliedC (fun t n => (rich t n).old.old.old) (Atom.fresh (.set .nat) _)
          tf.old.old.old (Term.here B a).old.old

theorem polyCandidate {s : SortTy} (F : PolyFamily B s) (hs : s.level < B.level) :
    ∃ E : Nat, ∀ f : Q B, setMem B E f ↔ PolyC F f := by
  have h : Predicate B (PolyC F) := witnessPolyC F hs (root.next _) (Term.here B _)
  obtain ⟨E,hE⟩ := h.comprehension B.enough
  exact ⟨E,fun f => by unfold setMem; simpa only [lit_raw] using hE (raw f)⟩

theorem polyGen {s : SortTy} (F : PolyFamily B s) (E : Nat)
    (hE : ∀ f : Q B, setMem B E f ↔ PolyC F f) (f : Q B)
    (hcf : Canon .term f) (hf : tagN f = Aperture.PRA.lit 3)
    (hbody : ∀ a : Q B, Canon .ty a → ∀ C : Ob s, ∀ D : Nat, F.rel a C D →
      ∀ u, Canon .term u → TmTySubN a (l (r f)) u Aperture.PRA.Z → CComp D u) :
    CComp E f := by
  have hv : CValue f := ⟨hcf,.inr hf⟩
  apply relCompValue (canonicalCompRelation B) E f hv
  apply (hE f).mpr
  refine ⟨hv,?_⟩
  intro a ha C D hF
  exact compGenCanonical D f a hcf hf ha (hbody a ha C D hF)

theorem polySpec {s : SortTy} (F : PolyFamily B s) (E D : Nat)
    (hE : ∀ f : Q B, setMem B E f ↔ PolyC F f) (f a : Q B)
    (ha : Canon .ty a) (C : Ob s) (hF : F.rel a C D) (hf : CComp E f) :
    SpecAppliedC D f a :=
  compSpecCanonical D E f a ha (fun f _ h => (hE f).mp h |>.2 a ha C D hF) hf

#print axioms polyCandidate
#print axioms polyGen
#print axioms polySpec
end
end NativeLongAsk.FinitePlan.Numeric
