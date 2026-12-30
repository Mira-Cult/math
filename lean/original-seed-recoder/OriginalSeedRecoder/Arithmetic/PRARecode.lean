import OriginalSeedRecoder.Arithmetic.PRASkip

/-! Commuting square from the one-header recognizer to the two-header one. -/
namespace Aperture.PRA.Specialize
open Bridge Code Exec Graded
variable {M : Type} [Ops M] [Model M]

def wrap (g z : M) := pairN (pairN g (F z)) (G z)
def mark (g t : M) := cond t Z (S (wrap g (P t)))
def inject (g s : M) := pairN (F s) (mark g (G s))

theorem wrapPair (g d q : M) : wrap g (pairN d q) = pairN (pairN g d) q := by
  rw [wrap,fstPair,sndPair]
theorem markZ (g : M) : mark g Z = Z := by rw [mark,condZ]
theorem markS (g z : M) : mark g (S z) = S (wrap g z) := by rw [mark,condS,predS]
theorem injectPair (g w t : M) : inject g (pairN w t) = pairN w (mark g t) := by
  rw [inject,fstPair,sndPair]

theorem staticDispatch (g : Nat) (d x k op a : E) :
    Wide.dispatch g d x k op a = Wide.Dynamic.dispatch (constant g) d x k op a := rfl

theorem machines (g : Nat) (d q a : M) :
    at1 Wide.Dynamic.machine (pairN (pairN (pairN (lit g) d) q) a) =
      at1 (Wide.machine g) (pairN (pairN d q) a) := by
  unfold at1 Wide.Dynamic.machine Wide.machine
  simp only [staticDispatch,pra_exec,pra_eval]

theorem carryRule (g d u : M) :
    cond u Z (S (pairN (pairN g d) (P u))) =
      mark g (cond u Z (S (pairN d (P u)))) := by
  rcases casesZS u with rfl|⟨s,rfl⟩
  · rw [condZ,condZ,markZ]
  · rw [condS,condS,markS,wrapPair]

theorem kernels (g : Nat) (d q a : M) :
    at2 Wide.Dynamic.kernel (pairN (pairN (lit g) d) q) a =
      mark (lit g) (at2 (Wide.kernel g) (pairN d q) a) := by
  unfold at2 Wide.Dynamic.kernel Wide.kernel
  rw [oneE,pairE,Equations.proj,Equations.proj,oneE,pairE,Equations.proj,Equations.proj]
  change at1 (Wide.carry _ _) (pairN (pairN (pairN (lit g) d) q) a) =
    mark (lit g) (at1 (Wide.carry _ _) (pairN (pairN d q) a))
  unfold at1 Wide.carry
  rw [chooseE,chooseE]
  simp only [pra_eval,pra_exec]
  have eq := machines g d q a
  unfold at1 at eq
  rw [eq]
  exact carryRule _ _ _

theorem inactive (f : PR 2) (a v : M) :
    at1 (advance f) (pairN (consN a v) Z) = pairN (consN a v) Z := by
  unfold at1 advance
  simp only [pra_eval,consN,push,Fin.cases_zero]

theorem advancePair (g : Nat) (w t : M) :
    at1 (advance Wide.Dynamic.kernel) (pairN w (mark (lit g) t)) =
      inject (lit g) (at1 (advance (Wide.kernel g)) (pairN w t)) := by
  rcases split w with rfl|⟨a,v,rfl⟩
  · rw [advanceStop,advanceStop,injectPair]
  rcases casesZS t with rfl|⟨s,rfl⟩
  · rw [markZ,inactive,inactive,injectPair,markZ]
  rw [← decode s,markS,wrapPair,advanceLive,advanceLive,injectPair,kernels]

theorem commute (g : Nat) (s : M) :
    at1 (advance Wide.Dynamic.kernel) (inject (lit g) s) =
      inject (lit g) (at1 (advance (Wide.kernel g)) s) := by
  rw [← decode s,injectPair,advancePair]

theorem inspect (g s : M) :
    at1 liveTest (inject g s) = at1 liveTest s := by
  unfold at1 liveTest inject
  simp only [pra_eval]
  rcases casesZS (G s) with e|⟨i,e⟩
  · rw [e,markZ]
  · rw [e,markS,condS,condS]

theorem recode (g : Nat) (n s : M) :
    run (advance Wide.Dynamic.kernel) n (inject (lit g) s) =
      inject (lit g) (run (advance (Wide.kernel g)) n s) := by
  refine Model.induction (fun i =>
    run (advance Wide.Dynamic.kernel) i (inject (lit g) s) =
      inject (lit g) (run (advance (Wide.kernel g)) i s)) (by pra_matrix) ?_ ?_ n
  · rw [runZ,runZ]
  · intro i ih
    rw [runS,ih,commute,runS]

theorem sameTest (g : Nat) (n s : M) :
    at1 liveTest (run (advance Wide.Dynamic.kernel) n (inject (lit g) s)) =
      at1 liveTest (run (advance (Wide.kernel g)) n s) := by
  rw [recode,inspect]

theorem fixedCheck (g : Nat) (d w : M) :
    at1 (Wide.legalCode g) (consN d w) =
      at1 liveTest (run (advance (Wide.kernel g)) w
        (pairN w (S (pairN d (lit Graded.Code.initial))))) := by
  unfold at1 Wide.legalCode Wide.accept
  simp only [pra_eval,consN,head,tail];rfl

theorem sameValid (g : Nat) (d w : M) :
    at1 Wide.literalValid (seat (lit g) d w) =
      at1 (Wide.legalCode g) (consN d w) := by
  rw [checkSeat,fixedCheck,← sameTest g,injectPair,markS,wrapPair]

#print axioms kernels
#print axioms sameValid
end Aperture.PRA.Specialize
