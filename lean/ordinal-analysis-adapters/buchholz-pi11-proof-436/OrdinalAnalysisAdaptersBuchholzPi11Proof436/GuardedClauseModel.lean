import OrdinalAnalysisAdaptersBuchholzPi11Proof436.GuardedRosterPRA
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open Aperture.Bridge Aperture.PRA
attribute [local instance] Classical.propDecidable
variable {M : Type} [Ops M] [Model M]
def directModel (history : PR 2) (op : PR 3) (s : Nat) (args : List M) : Prop :=
    eval (runtimePredicatePR history op s args.length) (fun i=>args[i.val])=Aperture.PRA.O
def termValues (ν : Nat→M) (xs : List NTerm) : List M := xs.map (fun t=>(praNTerm t).val ν)
omit [Model M] in
theorem directModelRead (history : PR 2) (op : PR 3) (s : Nat) (xs : List NTerm) (ν : Nat→M) :
    (praLiteral history op (.arith s xs true)).holds ν ↔ directModel history op s (termValues ν xs) := by
  unfold praLiteral praArithAtom directModel termValues
  simp only [ite_true,Aperture.PRA.Object.Fm.holds,Aperture.PRA.Object.Tm.valSucc,Aperture.PRA.Object.Tm.valZero]
  change eval (runtimePredicatePR history op s xs.length) (fun i=>(praNTerm xs[i.val]).val ν)=Aperture.PRA.O ↔ _
  have aux (n m : Nat) (e : n=m) (f : Fin n→M) (g : Fin m→M)
      (h : ∀ i, f i=g (Fin.cast e i)) :
      eval (runtimePredicatePR history op s n) f=eval (runtimePredicatePR history op s m) g := by
    subst m
    congr 1
    funext i
    exact h i
  apply Iff.of_eq
  congr 1
  apply aux _ _ (List.length_map _).symm
  intro i
  simp only [List.getElem_map,Fin.val_cast]

theorem termValuesShift (ν : Nat→M) (xs : List NTerm) :
    termValues ν (guardedShift xs)=termValues (fun n=>ν (n+3)) xs := by
  unfold termValues guardedShift
  rw [List.map_map]
  congr 1
  funext t
  exact modelNTermRename ν t _

theorem guardShiftModel (history : PR 2) (op : PR 3) (g : Guard) (ν : Nat→M) :
    (praLiteral history op (g.shift 3).literal).holds ν ↔
      (praLiteral history op g.literal).holds (fun n=>ν (n+3)) := by
  have e : (g.shift 3).literal=g.literal.rename (fun n=>n+3) := rfl
  rw [e]
  exact modelArithRename ν history op g.literal (by trivial) _

theorem guardedStepClauseOfModel (history : PR 2) (op : PR 3) (step src dst : Nat) (as bs : List NTerm) (gs : List Guard)
    (law : ∀ (N : Type) [Ops N] [Model N] (ν : Nat→N) (c d l : N),
      (∀ g∈gs,(praLiteral history op g.literal).holds ν) →
      directModel history op src (termValues ν as ++[c]) →
      directModel history op step [d,c,l] →
      directModel history op dst (termValues ν bs ++[d])) :
    ClauseProof history op (guardedStepRoster step src dst as bs gs) := by
  unfold guardedStepRoster
  let pre := Formula.arith step [.var 0,.var 2,.var 1] true ::
      Formula.arith src (guardedShift as++[.var 2]) true :: (gs.map (fun g=>g.shift 3)).map Guard.literal
  have e : pre.map Formula.neg = .arith step [.var 0,.var 2,.var 1] false ::
      .arith src (guardedShift as++[.var 2]) false :: (gs.map (fun g=>g.shift 3)).map Guard.falseLit := by
    simp [pre,List.map_map,Guard.falseLit,Formula.neg,Function.comp_def]
  rw [←e]
  apply arithmeticImpModel history op _ pre (by trivial)
  · intro A hA
    simp only [pre,List.mem_cons] at hA
    rcases hA with rfl|rfl|hA
    · trivial
    · trivial
    · obtain ⟨g,hg,rfl⟩:=List.mem_map.mp hA
      trivial
  · intro N _ _ ν h
    have hG : ∀ g∈gs,(praLiteral history op g.literal).holds (fun n=>ν (n+3)) := by
      intro g hg
      apply (guardShiftModel history op g ν).mp
      apply h
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map.mpr
        ⟨g.shift 3,List.mem_map.mpr ⟨g,hg,rfl⟩,rfl⟩))
    have hS := (directModelRead history op step [.var 0,.var 2,.var 1] ν).mp
      (h _ List.mem_cons_self)
    have hR := (directModelRead history op src (guardedShift as++[.var 2]) ν).mp
      (h _ (List.mem_cons_of_mem _ List.mem_cons_self))
    apply (directModelRead history op dst (guardedShift bs++[NTerm.var 0]) ν).mpr
    have hmap (xs : List NTerm) (j : Nat) : termValues ν (guardedShift xs++[.var j])=
        termValues (fun n=>ν (n+3)) xs++[ν j] := by
      unfold termValues at *
      rw [List.map_append]
      exact congrArg (·++[ν j]) (termValuesShift ν xs)
    rw [hmap] at hR ⊢
    exact law N (fun n=>ν (n+3)) (ν 2) (ν 0) (ν 1) hG hR hS

#print axioms guardedStepClauseOfModel
end ParameterFreeReaders.Buchholz.ID.Candidates
