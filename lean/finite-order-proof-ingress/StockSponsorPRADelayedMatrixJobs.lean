import StockSponsorPRADelayedMatrixOpen

/-!
**Search terms** · EqSubst | Matrix recursion | child jobs | quantifier-free validity | two signed contexts
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
namespace StockSponsor.PRA.Delayed.Covariance
open Aperture.Bridge (PR)
open Aperture.PRA
open Aperture.Code (inc)
open Static (Rep Branch)
open Static.Matrix (rules View)
open StockD4BotRender (entryTag)
open Z3Source (Fm SortTy Tm)
open RichGentzen (E Br Tree)
attribute [local instance] Classical.propDecidable
variable {M : Type} [Ops M] [Model M]
variable {X : Type} {u : X → Nat} {v : X → View} {f : X → Fm} {c : X → Br}

open Static (Task Clause Calc)
open StockNatMatrixCov (Cell)
open Static.Matrix (Slot)
open StockIndexedUnifiedPRRawPaintRows (mapVec)

open Numeric (held)
open StockModelOrderedCat (size)
open StockModelEmptyGuardRoster (binary_m)
variable {s : X → SortTy} {a : X → E} {i : X → Nat}

open Numeric (bindScope guard slot guard_rep bind_eval level_val slot_eval)
open Linked (rightF rightT impF applyT rightF_eval rightT_eval impF_eval)
open Closing (proof)

open Numeric
open StockModelSourceGrammar (Parsed)

open Closing (inside check_deny check_affirm check_split check_offer)
open Linked (pairTerm binaryTerm wordTerm secondTerm atTerm Below Covers)

def job (f v C : M) := pairN f (pairN v C)
def V (w : M) := F (G w)
def roof (w : M) := G (G w)

def Valid (I : M → Prop) (w : M) :=
  Parsed .formula (F w) → I w → Own (F w) (V w) (roof w) →
    treeCheckM (at1 buildPR w) (roof w) = O

def Accept (I : M → Prop) (f v C : M) :=
  Parsed .formula f → I (job f v C) → Own f v C → treeCheckM (build f v C) C = O

theorem valid_job (I : M → Prop) (f v C : M) :
    Valid I (job f v C) ↔ Accept I f v C := by
  simp only [Valid,Accept,job,V,roof,fstPair,sndPair,build]

omit [Model M] in
theorem valid_qf {I : M → Prop} (q : QF I) : QF (Valid I) := by
  refine QF.imp (by unfold Parsed F; pra_matrix) (.imp q (.imp ?_ ?_))
  · unfold Own Signed render lscope rscope memM sPosM sNegM node1M consN V roof F G pairN tri
    pra_matrix
  unfold treeCheckM roof G
  pra_matrix

def negJob (f v C : M) := job f (reverse (node1M 3 f) v C) (negRoof f v C)

def impStack (f g v C : M) :=
  let l := render f (lscope v)
  let r := render g (lscope v)
  let x := render f (rscope v)
  let y := render g (rscope v)
  let A := eConjM l (eNegM r)
  let B := eConjM x (eNegM y)
  consN (sPosM x) (consN (sPosM (eNegM y))
    (consN (sPosM B) (consN (sNegM A) C)))

def impLeft (f g v C : M) :=
  let l := render f (lscope v)
  job f (reverse (node2M 4 f g) v C) (consN (sNegM l) (impStack f g v C))
def impRight (f g v C : M) :=
  let r := render g (lscope v)
  let y := render g (rscope v)
  job g v (consN (sNegM y) (consN (sPosM r) (consN (sNegM (eNegM r)) (impStack f g v C))))

def conjStack (f g v C : M) :=
  let l := render f (lscope v)
  let r := render g (lscope v)
  consN (sPosM l) (consN (sPosM r) C)
def conjLeft (f g v C : M) :=
  let x := render f (rscope v)
  job f v (consN (sNegM x) (conjStack f g v C))
def conjRight (f g v C : M) :=
  let y := render g (rscope v)
  job g v (consN (sNegM y) (conjStack f g v C))

def disjStack (f g v C : M) :=
  let l := render f (lscope v)
  let r := render g (lscope v)
  let x := render f (rscope v)
  let y := render g (rscope v)
  let A := eConjM (eNegM l) (eNegM r)
  let B := eConjM (eNegM x) (eNegM y)
  consN (sPosM (eNegM x)) (consN (sPosM (eNegM y))
    (consN (sPosM B) (consN (sNegM A) C)))

def disjLeft (f g v C : M) :=
  let l := render f (lscope v)
  let x := render f (rscope v)
  job f v (consN (sNegM x) (consN (sPosM l) (consN (sNegM (eNegM l)) (disjStack f g v C))))
def disjRight (f g v C : M) :=
  let r := render g (lscope v)
  let y := render g (rscope v)
  job g v (consN (sNegM y) (consN (sPosM r) (consN (sNegM (eNegM r)) (disjStack f g v C))))

noncomputable def allJob (s f v C : M) :=
  let H := allFrame s f v C
  job f (extend v s (issued s C) H (lit 5)) H
noncomputable def exJob (s f v C : M) :=
  let H := exFrame s f v C
  job f (extend v s (issued s (negLeft s f v C)) H (lit 4)) H

def Atomic (I : M → Prop) (j : Nat) :=
  ∀ s a b v C : M, Parsed .term a → Parsed .term b → Accept I (node3M j s a b) v C

structure Laws (I : M → Prop) : Prop where
  qf : QF I
  scopes : ∀ f v C, I (job f v C) → StableScope (lscope v) ∧ StableScope (rscope v)
  eq : Atomic I 1
  mem : Atomic I 2
  neg : ∀ f v C, I (job (node1M 3 f) v C) → I (negJob f v C)
  imp : ∀ f g v C, I (job (node2M 4 f g) v C) → I (impLeft f g v C) ∧ I (impRight f g v C)
  conj : ∀ f g v C, I (job (node2M 5 f g) v C) → I (conjLeft f g v C) ∧ I (conjRight f g v C)
  disj : ∀ f g v C, I (job (node2M 6 f g) v C) → I (disjLeft f g v C) ∧ I (disjRight f g v C)
  all : ∀ s f v C, I (job (node2M 7 s f) v C) → I (allJob s f v C)
  ex : ∀ s f v C, I (job (node2M 8 s f) v C) → I (exJob s f v C)

#print axioms valid_qf
end StockSponsor.PRA.Delayed.Covariance
