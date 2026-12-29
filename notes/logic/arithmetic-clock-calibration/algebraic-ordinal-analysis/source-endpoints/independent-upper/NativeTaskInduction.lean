import NativePruningProjection
import OriginalSeedRecoder.Arithmetic.PRAHistory

/-! The numerical worklist checker implies membership in the least
internally closed relational task semantics. This bridges finite
arithmetic receipt checking to same-sort inductive reasoning. -/
namespace NativeLongAsk.FinitePlan.Numeric
open Z3Source Z3Source.Diagram
open Aperture.Names Aperture.Names.Mixed Aperture.Names.Mixed.Numerics
open Aperture.Bridge Aperture.Code Aperture.Formula Aperture.MarkerAddress
open Aperture.MarkerAddress.Model
noncomputable section
variable {B : Base}

def childN (w : Q B) (es : List LX) : Q B :=
  packN (es.map (fun e => Aperture.PRA.at1 e.compile w))

def TaskClosed (A : Nat) : Prop :=
  ∀ w : Q B, ∀ c ∈ relCases, (∀ g ∈ c.guards, LG.holdsModel w g) →
    (∀ es ∈ c.children, setMem B A (childN w es)) → setMem B A w

def TaskValid (w : Q B) : Prop :=
  ∀ A : Nat, TaskClosed (B:=B) A → setMem B A w

theorem groupCase (g : Nat) (hg : g ∈ [0,1,2,3,4,5,6,7]) (c : LCase) (hc : c ∈ relGroup g) :
    c ∈ relCases := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals simp_all [relGroup,relCases]

def ListMem (A : Nat) (w : Q B) : Prop :=
  ∀ i : Q B, i < Aperture.PRA.Rows.width w → setMem B A (Aperture.PRA.Rows.slot i w)

def StackMem (A : Nat) (st : Q B) : Prop :=
  st ≠ Aperture.PRA.Z ∧ ListMem (B:=B) A (Aperture.PRA.P st)

theorem witnessListMem {Y : Type} {a : Y → Assign.Map} {f : Y → Q B}
    (rich : Rich a) (A : Nat) (tf : Term a f) :
    Form B.table a (fun y => ListMem A (f y)) := by
  unfold ListMem
  apply allQ
  apply Form.arr
  · exact witnessLt (Term.here B _) (witnessWidth tf.old)
  · exact witnessSetMem (fun t n => (rich t n).old) A (witnessSlot (Term.here B _) tf.old)

theorem witnessStackMem {Y : Type} {a : Y → Assign.Map} {f : Y → Q B}
    (rich : Rich a) (A : Nat) (tf : Term a f) :
    Form B.table a (fun y => StackMem A (f y)) := by
  apply Form.conj
  · exact Form.neg (same tf (Term.fixed rich Aperture.PRA.Z))
  · exact witnessListMem rich A (termPRA1 pred tf)

theorem listMemCons (A : Nat) (x w : Q B) :
    ListMem A (Aperture.PRA.consN x w) ↔ setMem B A x ∧ ListMem A w := by
  unfold ListMem
  rw [Aperture.PRA.Rows.widthCons,praSucc]
  constructor
  · intro h
    refine ⟨?_,?_⟩
    · have e := h 0 (lt_s (zero_le _))
      rw [← praZero B] at e
      rwa [Aperture.PRA.Rows.slotZ] at e
    · intro i hi
      have e := h (Numerics.S i) (by
        change Numerics.S (Numerics.S i) ≤ Numerics.S (Aperture.PRA.Rows.width w)
        exact s_mono hi)
      rw [← praSucc,Aperture.PRA.Rows.slotS] at e
      exact e
  · rintro ⟨hx,hw⟩ i hi
    rcases Numerics.split i with eq|⟨j,eq⟩
    · rw [eq]
      rw [← praZero B]
      rwa [Aperture.PRA.Rows.slotZ]
    · rw [eq] at hi ⊢
      rw [← praSucc,Aperture.PRA.Rows.slotS]
      apply hw
      exact s_cancel hi

theorem childListMem (A : Nat) (w t : Q B) (cs : List (List LX))
    (h : ListMem A ((cs.map (childN w)).foldr Aperture.PRA.consN t)) :
    (∀ es ∈ cs, setMem B A (childN w es)) ∧ ListMem A t := by
  induction cs with
  | nil => exact ⟨by simp,h⟩
  | cons es cs ih =>
    simp only [List.map_cons,List.foldr_cons] at h
    obtain ⟨hx,ht⟩ := (listMemCons A _ _).mp h
    obtain ⟨hc,ht'⟩ := ih ht
    refine ⟨?_,ht'⟩
    intro e he
    rcases List.mem_cons.mp he with rfl|he
    · exact hx
    · exact hc _ he

theorem stackBack (A : Nat) (hA : TaskClosed (B:=B) A) (st : Q B)
    (h : StackMem A (Aperture.PRA.at1 relWorkStepPR st)) :
    StackMem A st := by
  rcases Classical.em (st = Aperture.PRA.Z) with hz|hz
  · rw [hz,relFrozenZero] at h
    exact False.elim (h.1 rfl)
  rcases Classical.em (st = Aperture.PRA.O) with ho|ho
  · rw [ho,relFrozenOne] at h
    rw [ho]
    exact h
  obtain ⟨w,t,hwt⟩ := Aperture.PRA.Specialize.split (Aperture.PRA.P st) |>.resolve_left (by
    intro eq
    rcases Aperture.PRA.casesZS st with e|⟨u,e⟩
    · exact hz e
    · rw [e,Aperture.PRA.predS] at eq
      exact ho (e.trans (congrArg Aperture.PRA.S eq)))
  have he := relWorkModel st hz ho
  rw [hwt,Aperture.PRA.headCons,Aperture.PRA.tailCons] at he
  rw [he] at h
  obtain ⟨g,hg,hf,he'⟩ := dispatchModel [0,1,2,3,4,5,6,7] w t h.1
  rw [relLocalPR,he'] at h
  obtain ⟨c,hc,hguard,hnext⟩ := localModel (relGroup g) w t h.1
  rw [hnext] at h
  have hl := h.2
  rw [Aperture.PRA.predS,childStack] at hl
  obtain ⟨hchild,ht⟩ := childListMem A w t c.children hl
  have hw := hA w c (groupCase g hg c hc) hguard hchild
  refine ⟨hz,?_⟩
  rw [hwt]
  exact (listMemCons A w t).mpr ⟨hw,ht⟩

theorem runBack (A : Nat) (hA : TaskClosed (B:=B) A) (n : Q B) :
    ∀ st : Q B, StackMem A (Aperture.PRA.run relWorkStepPR n st) → StackMem A st := by
  let P (n : Q B) := ∀ st : Q B, StackMem A (Aperture.PRA.run relWorkStepPR n st) → StackMem A st
  have hp : Predicate B P := by
    apply allQ
    apply Form.arr
    · exact witnessStackMem ((root.next _).next _) A (termRun relWorkStepPR ((Term.here B base).old) (Term.here B _))
    · exact witnessStackMem ((root.next _).next _) A (Term.here B _)
  apply inductionQ hp
  · intro st
    rw [← praZero,Aperture.PRA.runZ]
    exact id
  · intro n ih st h
    rw [← praSucc,Aperture.PRA.History.runFirst] at h
    exact stackBack A hA st (ih (Aperture.PRA.at1 relWorkStepPR st) h)

theorem sourceTaskValid (z : Q B) (h : Aperture.PRA.at1 sourceRelPR z = Aperture.PRA.O) :
    TaskValid (initTask z) := by
  intro A hA
  have hrun := (sourceRelModel z).mp h
  have hall : StackMem A (Aperture.PRA.run relWorkStepPR (Aperture.PRA.at1 budgetRelPR z) (Aperture.PRA.at1 initRelPR z)) := by
    rw [hrun]
    refine ⟨Aperture.PRA.Equations.nz _,?_⟩
    change ListMem A (Aperture.PRA.P (Aperture.PRA.S Aperture.PRA.Z))
    rw [Aperture.PRA.predS]
    intro i hi
    rw [Aperture.PRA.Rows.widthNil,praZero] at hi
    exact False.elim (no_lt_zero _ hi)
  have hinit := (runBack A hA _ _ hall).2
  rw [initRelModel,Aperture.PRA.predS] at hinit
  exact ((listMemCons A _ _).mp hinit).1

#print axioms stackBack
#print axioms runBack
#print axioms sourceTaskValid
end
end NativeLongAsk.FinitePlan.Numeric

namespace NativeLongAsk.FinitePlan.Numeric
open Z3Source Z3Source.Diagram
open Aperture.Names Aperture.Names.Mixed Aperture.Names.Mixed.Numerics
open Aperture.Bridge Aperture.Code Aperture.Formula Aperture.MarkerAddress
noncomputable section
variable {B : Base}

theorem witnessMemberVar {Y : Type} {a : Y → Assign.Map}
    {f : Y → Q B} {A : Y → Nat} (u : Term a f) (hA : Atom a (.set .nat) A) :
    Form B.table a (fun y => setMem B (A y) (f y)) := by
  have h : Form B.table a (fun y => ∃ t : NumTm, Numerics.lit B t = f y ∧ Member B.table .nat t (A y)) := by
    apply Form.some (s := .nat) B.low
    exact Form.conj (u.emit (Lift.next _ .nat) (Atom.fresh .nat _))
      (Form.mem B.table B.enough (Atom.fresh .nat _) hA.old)
  refine h.iffOf fun y => ⟨?_,?_⟩
  · rintro ⟨t,e,hm⟩
    unfold setMem
    exact Member.change B.enough (lit_eq.mp (e.trans (lit_raw _).symm)) hm
  · intro h
    exact ⟨raw (f y),lit_raw _,h⟩

theorem listForall {Y : Type} {a : Y → Assign.Map} {T : Type} (xs : List T)
    (P : T → Y → Prop) (h : ∀ t ∈ xs, Form B.table a (P t))
    (rich : Rich a) : Form B.table a (fun y => ∀ t ∈ xs, P t y) := by
  induction xs with
  | nil =>
    have e := same (Term.fixed (B:=B) rich (0:Q B)) (Term.fixed rich (0:Q B))
    exact e.iffOf fun _ => by simp
  | cons x xs ih =>
    have e := Form.conj (h x (List.mem_cons_self)) (ih (fun t ht => h t (List.mem_cons_of_mem _ ht)))
    refine e.iffOf fun _ => ⟨?_,?_⟩
    · rintro ⟨h1,h2⟩ t ht
      rcases List.mem_cons.mp ht with rfl|hm
      · exact h1
      · exact h2 t hm
    · intro h
      exact ⟨h _ List.mem_cons_self,fun t ht => h t (List.mem_cons_of_mem _ ht)⟩

theorem listExists {Y : Type} {a : Y → Assign.Map} {T : Type} (xs : List T)
    (P : T → Y → Prop) (h : ∀ t ∈ xs, Form B.table a (P t))
    (rich : Rich a) : Form B.table a (fun y => ∃ t ∈ xs, P t y) := by
  induction xs with
  | nil =>
    have e := Form.neg (same (Term.fixed (B:=B) rich (0:Q B)) (Term.fixed rich (0:Q B)))
    exact e.iffOf fun _ => by simp
  | cons x xs ih =>
    have e := Form.disj (h x (List.mem_cons_self)) (ih (fun t ht => h t (List.mem_cons_of_mem _ ht)))
    refine e.iffOf fun _ => ⟨?_,?_⟩
    · rintro (h1|⟨t,ht,h2⟩)
      · exact ⟨x,List.mem_cons_self,h1⟩
      · exact ⟨t,List.mem_cons_of_mem _ ht,h2⟩
    · rintro ⟨t,ht,hhx⟩
      rcases List.mem_cons.mp ht with rfl|hm
      · exact .inl hhx
      · exact .inr ⟨t,hm,hhx⟩

theorem witnessGuards {Y : Type} {a : Y → Assign.Map} {f : Y → Q B}
    (c : LCase) (rich : Rich a) (u : Term a f) :
    Form B.table a (fun y => ∀ g ∈ c.guards, LG.holdsModel (f y) g) := by
  apply listForall c.guards _ _ rich
  intro g hg
  have e := same (termPRA1 g.compile u) (Term.fixed rich Aperture.PRA.O)
  exact e.iffOf fun y => lgModel g (f y)

theorem witnessChild {Y : Type} {a : Y → Assign.Map} {f : Y → Q B}
    (es : List LX) (u : Term a f) :
    Term a (fun y => childN (f y) es) := by
  have e := termPRA1 (packPR (es.map LX.compile)) u
  have eq (w : Q B) : Aperture.PRA.at1 (packPR (es.map LX.compile)) w = childN w es := by
    unfold Aperture.PRA.at1 childN
    rw [packModel,List.map_map]
    rfl
  simpa only [eq] using e

theorem witnessClosed {Y : Type} {a : Y → Assign.Map}
    {A : Y → Nat} (rich : Rich a) (hA : Atom a (.set .nat) A) :
    Form B.table a (fun y => TaskClosed (B:=B) (A y)) := by
  apply allQ
  let u := Term.here B a
  let rr : Rich (ext .nat a) := fun t n => (rich t n).old
  apply listForall relCases _ _ rr
  intro c hc
  apply Form.arr
  · exact witnessGuards c rr u
  · apply Form.arr
    · apply listForall c.children _ _ rr
      intro es he
      exact witnessMemberVar (witnessChild es u) hA.old
    · exact witnessMemberVar u hA.old

/-- Task validity is definable at the same second-order sort as the
number-indexed worklist, including universal quantification over all
internal closed sets of tasks. -/
theorem witnessTaskValid {Y : Type} {a : Y → Assign.Map} {f : Y → Q B}
    (rich : Rich a) (u : Term a f) :
    Form B.table a (fun y => TaskValid (f y)) := by
  unfold TaskValid
  apply Form.every (s := .set .nat) B.enough
  apply Form.arr
  · exact witnessClosed (fun t n => (rich t n).old) (Atom.fresh (.set .nat) a)
  · exact witnessMemberVar u.old (Atom.fresh (.set .nat) a)

theorem taskRule (w : Q B) (c : LCase) (hc : c ∈ relCases)
    (hg : ∀ g ∈ c.guards, LG.holdsModel w g)
    (hchildren : ∀ es ∈ c.children, TaskValid (childN w es)) :
    TaskValid w := by
  intro A hA
  exact hA w c hc hg (fun es he => hchildren es he A hA)

theorem taskInduct (P : Q B → Prop) (hp : Predicate B P)
    (h : ∀ w : Q B, ∀ c ∈ relCases, (∀ g ∈ c.guards, LG.holdsModel w g) →
      (∀ es ∈ c.children, P (childN w es)) → P w)
    (w : Q B) (hw : TaskValid w) : P w := by
  obtain ⟨A,hA⟩ := hp.comprehension B.enough
  have cv (w : Q B) : setMem B A w ↔ P w := by
    unfold setMem; simpa only [lit_raw] using hA (raw w)
  have closed : TaskClosed (B:=B) A := by
    intro w c hc hg hchildren
    exact (cv w).mpr (h w c hc hg (fun es he => (cv _).mp (hchildren es he)))
  exact (cv w).mp (hw A closed)

def LocalValid (w : Q B) :=
    ∃ c ∈ relCases, (∀ g ∈ c.guards, LG.holdsModel w g) ∧
      ∀ es ∈ c.children, TaskValid (childN w es)

theorem witnessLocalValid : Predicate B (LocalValid (B:=B)) := by
  apply listExists relCases _ _ (root.next _)
  intro c hc
  apply Form.conj
  · exact witnessGuards c (root.next _) (Term.here B _)
  · apply listForall c.children _ _ (root.next _)
    intro es he
    exact witnessTaskValid (root.next _) (witnessChild es (Term.here B _))

theorem taskInvert (w : Q B) (h : TaskValid w) : LocalValid w := by
  apply taskInduct _ witnessLocalValid _ w h
  intro w c hc hg hchildren
  refine ⟨c,hc,hg,?_⟩
  intro es he
  obtain ⟨d,hd,hg',hh⟩ := hchildren es he
  exact taskRule _ d hd hg' hh

#print axioms witnessTaskValid
#print axioms taskInduct
#print axioms taskInvert
end
end NativeLongAsk.FinitePlan.Numeric
