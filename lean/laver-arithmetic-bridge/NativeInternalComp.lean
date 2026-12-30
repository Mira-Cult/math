import NativeTaskInduction
namespace NativeLongAsk.FinitePlan.Numeric
open Z3Source Z3Source.Diagram
open Aperture.Names Aperture.Names.Mixed Aperture.Names.Mixed.Numerics
open Aperture.Bridge Aperture.Code Aperture.Formula Aperture.MarkerAddress
noncomputable section
variable {B : Base}

def TaskStep (a b : Q B) : Prop := ∃ s d : Q B, TaskValid (taskN 7 a b s d)

theorem actualTaskStep (a b : Q B) (h : SourceEdge a b) : TaskStep a b := by
  obtain ⟨z,hz,rfl,rfl⟩ := h
  exact ⟨l (r (r (r z))),l (r (r z)),sourceTaskValid z hz⟩

theorem termCons {Y : Type} {a : Y → Assign.Map} {f g : Y → Q B}
    (u : Term a f) (v : Term a g) :
    Term a (fun y => Aperture.PRA.consN (f y) (g y)) := by
  have h := termPRA1 (inc (.proj 0)) (termPRA2 (Aperture.Code.pair (.proj 0) (.proj 1)) u v)
  have e (x y : Q B) : Aperture.PRA.at1 (inc (.proj 0)) (Aperture.PRA.at2 (Aperture.Code.pair (.proj 0) (.proj 1)) x y) = Aperture.PRA.consN x y := by
    unfold Aperture.PRA.at1 Aperture.PRA.at2
    rw [Aperture.PRA.incE,Aperture.PRA.Equations.proj,Aperture.PRA.pairE,Aperture.PRA.Equations.proj,Aperture.PRA.Equations.proj]
    rfl
  simpa only [e] using h

theorem termPack {Y : Type} {a : Y → Assign.Map} (fs : List (Y → Q B))
    (rich : Rich a) (hf : ∀ f ∈ fs, Term a f) :
    Term a (fun y => packN (fs.map (fun f => f y))) := by
  induction fs with
  | nil => exact Term.fixed rich Aperture.PRA.Z
  | cons f fs ih => exact termCons (hf _ List.mem_cons_self) (ih (fun f h => hf _ (List.mem_cons_of_mem _ h)))

theorem termTask {Y : Type} {a : Y → Assign.Map} {f g c d : Y → Q B}
    (k : Nat) (rich : Rich a) (tf : Term a f) (tg : Term a g) (tc : Term a c) (td : Term a d) :
    Term a (fun y => taskN k (f y) (g y) (c y) (d y)) := by
  apply termPack [fun _ => Aperture.PRA.lit k,f,g,c,d,fun _ => Aperture.PRA.Z,fun _ => Aperture.PRA.Z,fun _ => Aperture.PRA.Z] rich
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals first | exact Term.fixed rich _ | exact tf | exact tg | exact tc | exact td

theorem witnessTaskStep {Y : Type} {a : Y → Assign.Map}
    {f g : Y → Q B} (rich : Rich a) (u : Term a f) (v : Term a g) :
    Form B.table a (fun y => TaskStep (f y) (g y)) := by
  unfold TaskStep
  apply someQ
  apply someQ
  exact witnessTaskValid (fun t n => (rich t n).old.old)
    (termTask 7 (fun t n => (rich t n).old.old) u.old.old v.old.old (Term.here B a).old (Term.here B _))

def ValueN (t : Q B) := tagN t = Aperture.PRA.lit 1 ∨ tagN t = Aperture.PRA.lit 3

theorem witnessValue {Y : Type} {a : Y → Assign.Map} {f : Y → Q B}
    (rich : Rich a) (u : Term a f) : Form B.table a (fun y => ValueN (f y)) := by
  apply Form.disj
  · exact same (termPRA1 (tagPR (.proj 0)) u) (Term.fixed rich (Aperture.PRA.lit 1))
  · exact same (termPRA1 (tagPR (.proj 0)) u) (Term.fixed rich (Aperture.PRA.lit 3))

theorem nonstepOp (c : LCase) (hc : c ∈ relCases) :
    c ∈ stepCases ∨ ∃ k ∈ [0,1,2,3,4,5,6], opEq k ∈ c.guards := by
  simp only [relCases,List.mem_append] at hc
  rcases hc with ((((((hc|hc)|hc)|hc)|hc)|hc)|hc)
  · right
    simp [tyShiftCases] at hc
    rcases hc with rfl|rfl|rfl|rfl|rfl
    all_goals exact ⟨0,by simp,by simp [RC,matching]⟩
  · right
    simp [tySubCases] at hc
    rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals exact ⟨1,by simp,by simp [RC,matching]⟩
  · right
    simp [tmShiftCases] at hc
    rcases hc with rfl|rfl|rfl|rfl|rfl|rfl
    all_goals exact ⟨2,by simp,by simp [RC,matching]⟩
  · right
    simp [tmSubCases] at hc
    rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals exact ⟨3,by simp,by simp [RC,matching]⟩
  · right
    simp [tmTySubCases] at hc
    rcases hc with rfl|rfl|rfl|rfl|rfl|rfl
    all_goals exact ⟨4,by simp,by simp [RC,matching]⟩
  · right
    simp [churchCases] at hc
    rcases hc with rfl|rfl|rfl
    · exact ⟨5,by simp,by simp [RC]⟩
    · exact ⟨5,by simp,by simp [RC]⟩
    · exact ⟨6,by simp,by simp [RC]⟩
  · exact .inl hc

theorem taskStepInvert (a b s d : Q B) (h : TaskValid (taskN 7 a b s d)) :
    ∃ c ∈ stepCases, (∀ g ∈ c.guards, LG.holdsModel (taskN 7 a b s d) g) ∧
      ∀ es ∈ c.children, TaskValid (childN (taskN 7 a b s d) es) := by
  obtain ⟨c,hc,hg,he⟩ := taskInvert _ h
  rcases nonstepOp c hc with h|⟨k,hk,hop⟩
  · exact ⟨c,h,hg,he⟩
  · have e := hg _ hop
    task_guards
    have eq := litInj e
    subst k
    simp at hk

theorem valueNoTaskStep (v : Q B) (hv : ValueN v) (u : Q B) : ¬ TaskStep v u := by
  rintro ⟨s,d,h⟩
  obtain ⟨c,hc,hg,_⟩ := taskStepInvert _ _ _ _ h
  obtain ⟨k,hk,hkg⟩ := stepCaseInputTag c hc
  have ht := hg _ hkg
  task_guards
  rcases hv with hv|hv <;> rw [hv] at ht <;> have he := litInj ht <;> subst k <;> simp at hk

/-- A computation is the same-sort inductively generated closure of
the values in a supplied candidate set under every actual task-step.
The existential step premise excludes blocked nonvalues. -/
def EvalClosed (C A : Nat) : Prop :=
  (∀ t : Q B, ValueN t → setMem B C t → setMem B A t) ∧
    (∀ t : Q B, (∃ u, TaskStep t u) → (∀ u, TaskStep t u → setMem B A u) → setMem B A t)
def CompN (C : Nat) (t : Q B) : Prop := ∀ A, EvalClosed (B:=B) C A → setMem B A t

theorem compValueN (C : Nat) (t : Q B) (hv : ValueN t) (hc : setMem B C t) :
    CompN C t := fun _ h => h.1 t hv hc

theorem compStepN (C : Nat) (t : Q B) (hs : ∃ u, TaskStep t u)
    (h : ∀ u, TaskStep t u → CompN C u) : CompN C t :=
  fun A ha => ha.2 t hs (fun u hu => h u hu A ha)

theorem witnessEvalClosed {Y : Type} {a : Y → Assign.Map} {C A : Y → Nat}
    (rich : Rich a) (c : Atom a (.set .nat) C) (d : Atom a (.set .nat) A) :
    Form B.table a (fun y => EvalClosed (B:=B) (C y) (A y)) := by
  apply Form.conj
  · apply allQ
    apply Form.arr
    · exact witnessValue (fun t n => (rich t n).old) (Term.here B _)
    · apply Form.arr
      · exact witnessMemberVar (Term.here B _) c.old
      · exact witnessMemberVar (Term.here B _) d.old
  · apply allQ
    apply Form.arr
    · apply someQ
      exact witnessTaskStep (fun t n => (rich t n).old.old) (Term.here B a).old (Term.here B _)
    · apply Form.arr
      · apply allQ
        apply Form.arr
        · exact witnessTaskStep (fun t n => (rich t n).old.old) (Term.here B a).old (Term.here B _)
        · exact witnessMemberVar (Term.here B _) d.old.old
      · exact witnessMemberVar (Term.here B _) d.old

theorem witnessComp {Y : Type} {a : Y → Assign.Map} {C : Y → Nat} {f : Y → Q B}
    (rich : Rich a) (c : Atom a (.set .nat) C) (u : Term a f) :
    Form B.table a (fun y => CompN (C y) (f y)) := by
  apply Form.every (s := .set .nat) B.enough
  apply Form.arr
  · exact witnessEvalClosed (fun t n => (rich t n).old) c.old (Atom.fresh (.set .nat) a)
  · exact witnessMemberVar u.old (Atom.fresh (.set .nat) a)

theorem compInductN (C : Nat) (P : Q B → Prop) (hp : Predicate B P)
    (hv : ∀ t, ValueN t → setMem B C t → P t)
    (hs : ∀ t, (∃ u, TaskStep t u) → (∀ u, TaskStep t u → P u) → P t)
    (t : Q B) (hc : CompN C t) : P t := by
  obtain ⟨A,hA⟩ := hp.comprehension B.enough
  have cv (t : Q B) : setMem B A t ↔ P t := by
    unfold setMem; simpa only [lit_raw] using hA (raw t)
  have closed : EvalClosed (B:=B) C A := by
    exact ⟨fun t h1 h2 => (cv t).mpr (hv t h1 h2),
      fun t h1 h2 => (cv t).mpr (hs t h1 (fun u hu => (cv u).mp (h2 u hu)))⟩
  exact (cv t).mp (hc A closed)

theorem compNoSourcePrune (q : Nat) (C : Nat)
    (h : CompN (B:=B) C (Aperture.PRA.lit q)) :
    ¬ ∃ A : Nat, SourcePrune (B:=B) q A := by
  rintro ⟨A,hA⟩
  have hp := Form.neg (setMemPredicate B A)
  have hval : ∀ t : Q B, ValueN t → setMem B C t → ¬ setMem B A t := by
    intro t hv _ ht
    obtain ⟨u,he,_⟩ := hA.2 t ht
    exact valueNoTaskStep t hv u (actualTaskStep t u he)
  have hstep : ∀ t : Q B, (∃ u, TaskStep t u) → (∀ u, TaskStep t u → ¬ setMem B A u) → ¬ setMem B A t := by
    intro t _ hu ht
    obtain ⟨u,he,hmem⟩ := hA.2 t ht
    exact hu u (actualTaskStep t u he) hmem
  exact compInductN C _ hp hval hstep _ h hA.1

theorem compToLiteralOrder (qu tf cf : PR 1) (q : Nat) (C : Nat)
    (h : CompN (B:=B) C (Aperture.PRA.lit q)) :
    Terminates B.table (beforeCodePR (nativeI qu tf cf) q) :=
  sourceSNToKB qu tf cf q (compNoSourcePrune q C h)

#print axioms taskStepInvert
#print axioms witnessComp
#print axioms compToLiteralOrder
end
end NativeLongAsk.FinitePlan.Numeric
