import GradedClockACAProof.ArrowFloorProgressive
import GradedClockArithmetic.ClosedOpening.ConeOrder
import GradedClockArithmetic.ClosedOpening.ModelPrefix

/-!
# Progress at a decorated machine state in object arithmetic

Search terms · occupied child cones | prefix concatenation | FullInduction |
state closure | option code | blocked endpoint | Henkin diagram

A suffix that begins with a digit and still ends at a legal history
certifies that this digit returned a state. Applying the state premise
then gives a minimum in that entire child cone. The ordinary cone
progress proof combines these minima for the original set parameter.
-/
set_option autoImplicit false
namespace Aperture.Graded.Port.Numerical.StateProgress
open Aperture.PRA Aperture.PRA.Packed Aperture.Bridge Aperture.Code
open Aperture.Graded.ArrowFloor.Arithmetic
open Aperture.Graded.ArrowFloor.Candidate Aperture.Graded.ArrowFloor.Model
open L2Logic L2Logic.Arithmetized L2Logic.Arithmetized.Relation
open L2Logic.ACA0.Context L2Logic.ACA0.ArithmeticHenkin

variable {M : Type} [Aperture.PRA.Ops M] [Aperture.PRA.Model M]
variable {B : Nat → M → Prop} {f : PR 2} {H : Nat}

/-- The option code at the end of the actual decorated constituent. -/
def result (p : PR 2) (w : M) := finish p w (lit (stateCode start + 1))

theorem resultAt (p : PR 2) (w : M) :
    at1 (Words.resultPR p (stateCode start)) w = result p w := by
  unfold at1 Words.resultPR Words.iteratePR
  simp only [pra_eval, Aperture.PRA.push, Fin.cases_zero]
  rfl

theorem acceptedAt (p : PR 2) (w : M) :
    at1 (boardWordPR p) w = O ↔ result p w ≠ Z := by
  have e : at1 (boardWordPR p) w = cond (result p w) Z O := by
    unfold at1 boardWordPR Words.legalPR Words.iteratePR
    simp only [pra_eval, Aperture.PRA.push, Fin.cases_zero]
    unfold at1 liveTest
    simp only [pra_eval, Aperture.PRA.push, Fin.cases_zero]
    rfl
  rw [e]
  by_cases h : result p w = Z
  · rw [h,condZ]
    exact ⟨fun a => False.elim (Equations.nz _ a.symm), fun a => False.elim (a rfl)⟩
  · rw [condNZ h]
    exact ⟨fun _ => h, fun _ => rfl⟩

theorem endsAt (B : Nat → M → Prop) (p : PR 2) (w b k : M) :
    modelHolds B (ConeForm.endsAt p) (args3 w b k) ↔ result p w = S (pairN b k) := by
  let q := Words.resultPR p (stateCode start)
  change modelHolds B (eqF (one q (.proj 0)) (inc (pair (.proj 1) (.proj 2)))) _ ↔ _
  rw [eqModel, oneE, incE, pairE, Equations.proj, Equations.proj, Equations.proj]
  exact iff_of_eq (congrArg (fun z => z = S (pairN b k)) (resultAt p w))

private theorem composed {m k : Nat} (p : PR k) (gs : Fin k → PR m) (xs : Fin m → M) :
    eval (composeInputs p gs) xs = eval p (fun i => eval (gs i) xs) := by
  induction p with
  | zero | proj _ | succ | recN => simp only [composeInputs,Equations.zero,Equations.proj,Equations.comp]
  | comp f hs ih jh => simp only [composeInputs,Equations.comp,jh]

theorem projectModel {m k : Nat} (B : Nat → M → Prop) (r : Relation k)
    (idx : Fin k → Fin m) (xs : Fin m → M) :
    modelHolds B (r.project idx) xs ↔ modelHolds B r (fun i => xs (idx i)) := by
  induction r generalizing m with
  | check p => simp only [project,modelHolds,projectPR,Equations.comp,Equations.proj]
  | mem X p => simp only [project,modelHolds,composed,Equations.proj]
  | neg p ih => simp only [project,modelHolds,ih]
  | imp p q ih jh => simp only [project,modelHolds,ih,jh]
  | all p ih =>
    simp only [project,modelHolds,ih]
    apply forall_congr'
    intro x
    have e : (fun i => Fin.cases x xs (liftIndices idx i)) =
        Fin.cases x (fun i => xs (idx i)) := by
      funext i
      exact Fin.cases rfl (fun _ => rfl) i
    rw [e]

def Good (P : M → Prop) : Prop :=
  (∃ x, P x) → ∃ x, P x ∧ ∀ y, P y → at2 compareWords y x ≠ O

private theorem goodExact {m : Nat} (B : Nat → M → Prop) (H : Nat)
    (C : Relation (m+1)) (xs : Fin m → M) :
    modelHolds B (Cone.good H C ConeForm.earlier) xs ↔
      Good (fun x => B H x ∧ modelHolds B C (Fin.cases x xs)) := by
  unfold Cone.good Cone.occupied Cone.least Good
  simp only [modelHolds,modelEx,modelAnd,projectModel]
  have mem (x : M) : modelHolds B (Cone.member H C) (Fin.cases x xs) ↔
      B H x ∧ modelHolds B C (Fin.cases x xs) := by
    rw [Cone.member, modelAnd, modelHolds, Equations.proj]; rfl
  apply imp_congr (exists_congr mem)
  apply exists_congr
  intro x
  apply and_congr (mem x)
  apply forall_congr'
  intro y
  let ys := Fin.cases (motive := fun _ => M) y (Fin.cases x xs)
  have keep : (fun i => ys (Cone.other i)) = Fin.cases y xs := by
    funext i
    exact Fin.cases rfl (fun _ => rfl) i
  have onlyTwo : (fun i => ys (Cone.firstTwo i)) = args2 y x := by
    funext i
    exact Fin.cases rfl (fun j => Fin.cases rfl (fun l => Fin.elim0 l) j) i
  rw [keep,onlyTwo,mem]
  rfl

def member (p : PR 2) (P : M → Prop) (w x : M) :=
  P x ∧ result p x ≠ Z ∧ ∃ u, cat w u = x

theorem candidatesExact (I : FullInduction B) (p : PR 2) (w x : M) :
    modelHolds B (ConeForm.candidates p) (args2 x w) ↔
      result p x ≠ Z ∧ ∃ u, cat w u = x := by
  rw [ConeForm.candidates, modelAnd, modelHolds, modelHolds, oneE, twoE,
    Equations.proj, Equations.proj, acceptedAt, ModelPrefix.prefixExact I]
  rfl

theorem childExact (I : FullInduction B) (p : PR 2) (w i x : M) :
    modelHolds B (ConeForm.child p) (args3 x i w) ↔
      result p x ≠ Z ∧ ∃ u, cat (Child w i) u = x := by
  rw [ConeForm.child,Cone.restrict,modelAnd,projectModel]
  have keep : (fun j => args3 x i w (Cone.other j)) = args2 x w := by
    funext j
    exact Fin.cases rfl (fun k => Fin.cases rfl (fun l => Fin.elim0 l) k) j
  rw [keep,candidatesExact I]
  have append (u : M) : cat (Child w i) u = cat w (consN i u) := by
    rw [Child,catAssoc I,catPush I,catZero]
  constructor
  · rintro ⟨⟨ok,ext⟩,digit⟩
    obtain ⟨u,e⟩ := (ModelPrefix.digitExact I w x i ((ModelPrefix.prefixExact I _ _).mpr ext)).mp digit
    exact ⟨ok,u,(append u).trans e⟩
  · rintro ⟨ok,u,e⟩
    have d := (append u).symm.trans e
    have ext : ∃ z, cat w z = x := ⟨_,d⟩
    exact ⟨⟨ok,ext⟩,(ModelPrefix.digitExact I w x i
      ((ModelPrefix.prefixExact I _ _).mpr ext)).mpr ⟨u,d⟩⟩

private theorem goodAt (I : FullInduction B) (p : PR 2) (H : Nat) (w : M) :
    modelHolds B (ConeForm.good p H) (Fin.cases w Fin.elim0) ↔
      Good (member p (B H) w) := by
  rw [ConeForm.good, goodExact]
  have e : (fun x => B H x ∧ modelHolds B (ConeForm.candidates p) (args2 x w)) =
      member p (B H) w := funext fun x => propext (and_congr_right fun _ => candidatesExact I p w x)
  exact iff_of_eq (congrArg Good e)

private theorem childGoodAt (I : FullInduction B) (p : PR 2) (H : Nat) (w i : M) :
    modelHolds B (Cone.good H (ConeForm.child p) ConeForm.earlier) (args2 i w) ↔
      Good (member p (B H) (Child w i)) := by
  rw [goodExact]
  have e : (fun x => B H x ∧ modelHolds B (ConeForm.child p) (args3 x i w)) =
      member p (B H) (Child w i) := funext fun x => propext (and_congr_right fun _ => childExact I p w i x)
  exact iff_of_eq (congrArg Good e)

def State (p : PR 2) (P : M → Prop) (b k : M) : Prop :=
  ∀ w, result p w = S (pairN b k) → Good (member p P w)

theorem TExact (I : FullInduction B) (p : PR 2) (H : Nat) (b k : M) :
    modelHolds B (ConeForm.T p H) (args2 b k) ↔ State p (B H) b k := by
  unfold State ConeForm.T
  rw [modelHolds]
  apply forall_congr'
  intro w
  rw [modelHolds,projectModel]
  apply imp_congr (endsAt B p w b k)
  have e : (fun _ : Fin 1 => args3 w b k 0) = Fin.cases w (Fin.elim0 : Fin 0 → M) := by
    funext i
    exact Fin.cases rfl (fun j => Fin.elim0 j) i
  rw [← goodAt I p H w,← e]; rfl

def guarded (p : PR 2) (H : Nat) : Relation 1 :=
  .imp (.all (.imp (ConeForm.hasChild p) (Cone.good H (ConeForm.child p) ConeForm.earlier)))
    (ConeForm.good p H)

/-- Validity in each arithmetic diagram of the unconditional cone proof. -/
theorem guardedInDiagram {Θ : L2.Form → Prop} (Dg : LogicalDiagram Θ) (p : PR 2)
    (H : Nat) (w : Number Dg) :
    letI := numberOps Dg
    modelHolds (predicateAssignment Dg) (guarded p H) (Fin.cases w Fin.elim0) := by
  letI := numberOps Dg
  let xs : Fin 1 → Number Dg := Fin.cases w Fin.elim0
  let ts := fun j => representative Dg (xs j)
  have e : (fun j => mkNumber Dg (ts j)) = xs := funext fun j => representativeExact Dg (xs j)
  have h : Dg.Has ((guarded p H).compile ts) :=
    Dg.apply (ConeOrder.guarded (Γ := []) p H ts) (by simp)
  have v := (relationTruth Dg (ZValue Dg).symm (fun t => (succValue Dg t).symm)
    (guarded p H) ts).mp h
  rw [e] at v
  exact v

theorem resultCat (I : FullInduction B) (p : PR 2) (w x : M) :
    result p (cat w x) = finish p x (result p w) :=
  finishCat I p w x _

theorem resultChild (I : FullInduction B) {w b k : M}
    (h : result f w = S (pairN b k)) (i : M) :
    result f (Child w i) = at2 f (pairN b k) i := by
  rw [Child, resultCat I, h, finishPush, finishZero]

/-- The occupation guard detects exactly a nonzero option code.
A blocked child needs only the empty suffix. -/
theorem hasChild (I : FullInduction B) {w b k : M}
    (h : result f w = S (pairN b k)) (i : M) :
    modelHolds B (ConeForm.hasChild f) (args2 i w) ↔ at2 f (pairN b k) i ≠ Z := by
  rw [ConeForm.hasChild,modelEx,← resultChild I h]
  constructor
  · rintro ⟨x,ok⟩ e
    obtain ⟨valid,u,rfl⟩ := (childExact I f w i x).mp ok
    exact valid (by rw [resultCat I,e,finishFail])
  · intro valid
    exact ⟨Child w i,(childExact I f w i _).mpr ⟨valid,Z,catNil I _⟩⟩

def Children (p : PR 2) (P : M → Prop) (b k : M) : Prop :=
  ∀ i b' k', at2 p (pairN b k) i = S (pairN b' k') → State p P b' k'

/-- The closure argument in a model with full arithmetic induction and
the guarded cone rule. The latter is a theorem in every proof diagram. -/
theorem stateClosed (I : FullInduction B)
    (progress : ∀ w, modelHolds B (guarded f H) (Fin.cases w Fin.elim0)) (b k : M)
    (h : Children f (B H) b k) : State f (B H) b k := by
  intro w endAt
  apply (goodAt I f H w).mp
  apply progress w
  intro i live
  have ok := (hasChild I endAt i).mp live
  rcases casesZS (at2 f (pairN b k) i) with e | ⟨n,e⟩
  · exact False.elim (ok e)
  · have code : at2 f (pairN b k) i = S (pairN (F n) (G n)) := by rw [e,decodePair]
    exact (childGoodAt I f H w i).mpr
      (h i _ _ code _ ((resultChild I endAt i).trans code))

/-! ## The literal closed derivations -/

/-- The five inputs in order are the new stack, new box, digit,
old box and old stack. -/
def edge (p : PR 2) : Relation 5 :=
  eqF (two p (pair (.proj 3) (.proj 4)) (.proj 2)) (inc (pair (.proj 1) (.proj 0)))

def children (p : PR 2) (H : Nat) : Relation 2 :=
  .all (.all (.all (.imp (edge p) ((ConeForm.T p H).project (args2 1 0)))))

def closure (p : PR 2) (H : Nat) : Relation 0 :=
  .all (.all (.imp (children p H) (ConeForm.T p H)))

def noMoves (p : PR 2) : Relation 2 :=
  .all (eqF (two p (pair (.proj 1) (.proj 2)) (.proj 0)) .zero)

def terminal (p : PR 2) (H : Nat) : Relation 0 :=
  .all (.all (.imp (noMoves p) (ConeForm.T p H)))

theorem childrenExact (I : FullInduction B) (p : PR 2) (H : Nat) (b k : M) :
    modelHolds B (children p H) (args2 b k) ↔ Children p (B H) b k := by
  unfold children Children
  rw [modelHolds]
  apply forall_congr'
  intro i
  rw [modelHolds]
  apply forall_congr'
  intro b'
  rw [modelHolds]
  apply forall_congr'
  intro k'
  rw [modelHolds,edge,eqModel,twoE,pairE,incE,pairE,projectModel]
  simp only [Equations.proj]
  apply imp_congr Iff.rfl
  let xs : Fin 5 → M := Fin.cases k' (Fin.cases b' (args3 i b k))
  have e : (fun j => xs (args2 (1 : Fin 5) 0 j)) = args2 b' k' := by
    funext j
    exact Fin.cases rfl (fun u => Fin.cases rfl (fun v => Fin.elim0 v) u) j
  rw [← TExact I p H b' k',← e]
  rfl

theorem noMovesExact (B : Nat → M → Prop) (p : PR 2) (b k : M) :
    modelHolds B (noMoves p) (args2 b k) ↔ ∀ i, at2 p (pairN b k) i = Z := by
  rw [noMoves,modelHolds]
  apply forall_congr'
  intro i
  rw [eqModel,twoE,pairE,Equations.proj,Equations.proj,Equations.proj,Equations.zero]
  rfl

theorem closureDerives {Θ : L2.Form → Prop} (p : PR 2) (H : Nat) :
    ACA0.Derives Θ ((closure p H).compile Fin.elim0) := by
  apply extractRelation (fun Dg => (ZValue Dg).symm) (fun Dg t => (succValue Dg t).symm)
    (closure p H)
  intro Dg
  letI := numberOps Dg
  letI := numberModel Dg
  have I : FullInduction (predicateAssignment Dg) := fullInduction Dg (ZValue Dg).symm (fun t => (succValue Dg t).symm)
  intro k b step
  exact (TExact I p H b k).mpr
    (stateClosed I (guardedInDiagram Dg p H) b k ((childrenExact I p H b k).mp step))

theorem terminalDerives {Θ : L2.Form → Prop} (p : PR 2) (H : Nat) :
    ACA0.Derives Θ ((terminal p H).compile Fin.elim0) := by
  apply extractRelation (fun Dg => (ZValue Dg).symm) (fun Dg t => (succValue Dg t).symm)
    (terminal p H)
  intro Dg
  letI := numberOps Dg
  letI := numberModel Dg
  have I : FullInduction (predicateAssignment Dg) := fullInduction Dg (ZValue Dg).symm (fun t => (succValue Dg t).symm)
  intro k b stopped
  have bad := (noMovesExact (predicateAssignment Dg) p b k).mp stopped
  apply (TExact I p H b k).mpr
  apply stateClosed I (guardedInDiagram Dg p H) b k
  intro i b' k' h
  exact False.elim (Equations.nz _ (h.symm.trans (bad i)))

open PALogic.Spec.PA (Term)
open L2Logic.ACA0.PRWellFoundedness
variable {Θ : L2.Form → Prop} {Γ : List L2.Form}

private theorem applyBinary (A B : Relation 2) (b k : Term)
    (proof : ACA0.Derives Θ ((Relation.all (.all (.imp A B))).compile Fin.elim0))
    (h : D Θ Γ (A.compile (pairTerms b k))) : D Θ Γ (B.compile (pairTerms b k)) := by
  let ts : Fin 1 → Term := Fin.cases k Fin.elim0
  have all := allCompileElim (.all (.imp A B)) Fin.elim0 k (lift proof (Γ := Γ))
  exact mp (allCompileElim (.imp A B) ts b all) h

/-- Direct elimination at arbitrary terms. The assumption ranges over
every digit and every possible returned pair of components. -/
theorem closeAt (p : PR 2) (H : Nat) (b k : Term)
    (h : D Θ Γ ((children p H).compile (pairTerms b k))) :
    D Θ Γ ((ConeForm.T p H).compile (pairTerms b k)) :=
  applyBinary (children p H) (ConeForm.T p H) b k (closureDerives p H) h

theorem terminalAt (p : PR 2) (H : Nat) (b k : Term)
    (h : D Θ Γ ((noMoves p).compile (pairTerms b k))) :
    D Θ Γ ((ConeForm.T p H).compile (pairTerms b k)) :=
  applyBinary (noMoves p) (ConeForm.T p H) b k (terminalDerives p H) h

private theorem emptyBranch (q : PR 1) (b i : M) :
    at2 (one (chooseZero (Aperture.Code.right (Aperture.Code.left (.proj 0)))
      (constant 0) q) (pair (.proj 0) (.proj 1))) (pairN b Z) i = Z := by
  unfold at2
  rw [oneE,pairE,Equations.proj,Equations.proj]
  unfold at1
  rw [chooseE,GE,FE,Equations.proj]
  simp only [Aperture.PRA.push,Fin.cases_zero,fstPair,sndPair,condZ,constE]
  rfl

/-- The machine inspects the stack before dispatch. The formula works
uniformly for any values of the three payload callbacks. -/
theorem emptyStack (d : Nat) (launch : PR 1) (build wire : PR 2) (b i : M) :
    at2 (transitionPR d launch build wire) (pairN b Z) i = Z := by
  unfold transitionPR runState
  exact emptyBranch _ b i

/-- The argument of extractRelation with free terms retained. A denial
of this particular instance seeds the arithmetic diagram. -/
theorem extractAt {m : Nat} (r : Relation m) (ts : Fin m → Term)
    (truth : ∀ Dg : LogicalDiagram Θ, letI := numberOps Dg
      modelHolds (predicateAssignment Dg) r (fun j => mkNumber Dg (ts j))) :
    D Θ [] (r.compile ts) := by
  apply Classical.byContradiction
  intro h
  let s : Seed Θ := ⟨[.neg (r.compile ts)],fun bad => h (fromDeny (Γ := []) bad)⟩
  let Dg := s.diagram
  have hs : Dg.Has (.neg (r.compile ts)) := s.hasHyp (n := 0) (by simp [s,Seed.stage])
  exact Dg.clash ((relationTruth Dg (ZValue Dg).symm (fun t => (succValue Dg t).symm)
    r ts).mpr (truth Dg)) hs

theorem emptyNoMoves (n d : Nat) (b : Term) :
    D Θ [] ((noMoves (boardNextPR n d)).compile (pairTerms b .zero)) := by
  apply extractAt
  intro Dg
  letI := numberOps Dg
  letI := numberModel Dg
  have e : (fun i => mkNumber Dg (pairTerms b .zero i)) = args2 (mkNumber Dg b) Z := by
    funext i
    exact Fin.cases rfl (fun j => Fin.cases (ZValue Dg).symm (fun k => Fin.elim0 k) j) i
  rw [e]
  apply (noMovesExact _ _ _ _).mpr
  exact emptyStack d launchPlanPR (buildDecisionPR n d) wireDecisionPR _

theorem emptyT (n d H : Nat) (b : Term) :
    D Θ Γ ((ConeForm.T (boardNextPR n d) H).compile (pairTerms b .zero)) :=
  terminalAt _ H b .zero (weaken (emptyNoMoves n d b) (by simp))

/-- The returned code one denotes the blocked position. Its state
premise follows from the actual stack test, for every set H. -/
theorem blockedT (n d H : Nat) :
    D Θ Γ ((ConeForm.T (boardNextPR n d) H).compile (pairTerms .zero .zero)) :=
  emptyT n d H .zero

theorem boardClosure (n d H : Nat) :
    ACA0.Derives Θ ((closure (boardNextPR n d) H).compile Fin.elim0) :=
  closureDerives _ _

end Aperture.Graded.Port.Numerical.StateProgress
