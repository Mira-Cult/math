import OrdinalAnalysisAdaptersPAClockReflection436.GoalMarkerGuard
import OrdinalAnalysisAdaptersPAClockReflection436.SequentMembership
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 10000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace PALogic.Spec.PA.Signed.FalsePlan
open PALogic.Spec.PA.Signed
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open Aperture.PRA.Packed.Course Aperture.PRA.Packed.Rows
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable

def memberBoundCheck : PR 2:=eqIf (two memberPR' (.proj 1) (.proj 0)) (constant 1)
    (leGuard (.proj 1) (.proj 0)) (constant 1)
theorem memberBoundCheckExact (w a:M):at2 memberBoundCheck w a=O↔member a w→a≤ₚw:=by
  unfold memberBoundCheck at2
  rw [eqIfE',constE,twoE,Equations.proj,Equations.proj]
  change (if member a w then eval (leGuard (.proj 1) (.proj 0)) (push w (push a Fin.elim0)) else O)=O↔_
  by_cases h:member a w
  · rw [ite_eq_left h,leGuardExact]
    rw [Equations.proj,Equations.proj]
    change a≤ₚw↔member a w→a≤ₚw
    exact ⟨fun h _=>h,fun H=>H h⟩
  · rw [ite_eq_right h];exact ⟨fun _ e=>False.elim (h e),fun _=>rfl⟩
theorem memberCodeBound (w a:M)(h:member a w):a≤ₚw:=by
  apply (memberBoundCheckExact w a).mp _ h
  apply strongBool memberBoundCheck a
  intro w ih
  apply (memberBoundCheckExact _ _).mpr
  intro h
  rcases splitWord w with z|⟨p,t,e⟩
  · rw [z,memberExact,deleteZero] at h;exact False.elim (h rfl)
  · rw [e] at h ⊢
    rcases (memberCons a p t).mp h with z|h
    · subst p;exact leTrans (leStep _) (consHeadGrows _ _)
    · exact leTrans ((memberBoundCheckExact _ _).mp (ih t (e ▸ consGrows p t)) h)
        (leTrans (leStep _) (consGrows _ _))

/-- All search coordinates are actual numbers. The finite bound is the
marker roster's code, which bounds every packed member, not a guessed
number of list entries. -/
def candidateKey (q w k a:M):M:=pairN q (pairN w (pairN k a))
def candidatePR : PR 2:=
  let m:=PR.proj (0:Fin 2)
  let d:=PR.proj (1:Fin 2)
  let q:=one first d
  let w:=one first (one second d)
  let k:=one first (one second (one second d))
  let a:=one second (one second (one second d))
  bitAnd (two memberPR' m w) (bitAnd (three goalMarkGuardPR q m k)
    (eqIf (one goalMarkLiteralPR m) a (constant 1) .zero))
theorem candidateExact (q w k a m:M):at2 candidatePR m (candidateKey q w k a)=O↔
    member m w∧at3 goalMarkGuardPR q m k=O∧at1 goalMarkLiteralPR m=a:=by
  unfold candidatePR at2
  simp only [bitAndEval,eqGuardEval,twoE,oneE,Equations.proj,Parametric.threeEActual]
  change member m (F (G (candidateKey q w k a))) ∧ at3 goalMarkGuardPR (F (candidateKey q w k a)) m (F (G (G (candidateKey q w k a))))=O ∧
    at1 goalMarkLiteralPR m=G (G (G (candidateKey q w k a)))↔_
  unfold candidateKey
  simp only [fstPair,sndPair]

def rosterFindPR : PR 2:=selectWithin candidatePR
def rosterFoundPR : PR 2:=two candidatePR (two rosterFindPR (.proj 0) (.proj 1)) (.proj 1)
theorem rosterFindExact (q w k a:M)(h:∃m:M,member m w∧at3 goalMarkGuardPR q m k=O∧at1 goalMarkLiteralPR m=a):
    let m:=at2 rosterFindPR w (candidateKey q w k a)
    member m w∧at3 goalMarkGuardPR q m k=O∧at1 goalMarkLiteralPR m=a:=by
  dsimp only
  obtain ⟨m,hm,g,l⟩:=h
  let d:=candidateKey q w k a
  have hm':at2 candidatePR m d=O:=(candidateExact _ _ _ _ _).mpr ⟨hm,g,l⟩
  have le:m≤ₚw:=memberCodeBound _ _ hm
  have nz:selectedM candidatePR (S w) d≠Z:=by
    intro z
    have no:=(selectedInvariant candidatePR d (S w)).1 z
    exact earlierRejects _ _ _ _ hm' (leSucc le) no
  have law:at2 rosterFindPR w d=P (selectedM candidatePR (S w) d):=by
    unfold rosterFindPR at2 selectWithin selectedM
    rw [oneE,twoE,incE,Equations.proj,Equations.proj]
    rfl
  apply (candidateExact _ _ _ _ _).mp
  rw [law]
  exact ((leastAcceptModelLocal _ _ _).mp ((selectedInvariant _ _ _).2.2 nz)).1
theorem rosterFoundExact (q w k a:M):at2 rosterFoundPR w (candidateKey q w k a)=O↔
    ∃m:M,member m w∧at3 goalMarkGuardPR q m k=O∧at1 goalMarkLiteralPR m=a:=by
  unfold rosterFoundPR at2
  rw [twoE,twoE,Equations.proj,Equations.proj]
  change at2 candidatePR (at2 rosterFindPR w (candidateKey q w k a)) (candidateKey q w k a)=O↔_
  rw [candidateExact]
  exact ⟨fun h=>⟨_,h⟩,fun h=>rosterFindExact _ _ _ _ h⟩
#print axioms memberCodeBound
#print axioms rosterFoundExact
end PALogic.Spec.PA.Signed.FalsePlan
