import OrdinalAnalysisAdaptersOrbitPositionsTyped436.FiniteRawTreeCompiler
set_option autoImplicit false
namespace NativeLongAsk.IterativeCollapseTerms
open OrderPotential OrderFormation OrderGradedTyping IterativeCollapseTypes
open NativeLongAsk.ParametricPR.Typed (cn cnIter cnSucc VTy CTy compile)
open NativeLongAsk.ParametricPR (embed)
open Aperture.Bridge Aperture.Code
variable {g : Nat} {Δ : List Kind} {Γ : List Ty} {A : Ty}

/-- Bounded, finite course-of-values iteration at an arbitrary proper
answer type. The table contains a numerical cursor and a total lookup
function, with values installed only at the current cursor. -/
def CourseTy (A : Ty) : Ty := record [CN,.arr CN A]
theorem courseFieldsG (ha : Graded g Δ A .star) :
    ∀ a ∈ [CN,.arr CN A], Graded g Δ a .star := by
  intro a h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact cnGraded _ _
  · exact .arr (cnGraded _ _) ha

theorem courseG (ha : Graded g Δ A .star) : Graded g Δ (CourseTy A) .star :=
  recordG (courseFieldsG ha)

def courseMk (n : Tm g Δ Γ CN) (f : Tm g Δ Γ (.arr CN A)) (ha : Graded g Δ A .star) :
    Tm g Δ Γ (CourseTy A) := mkRecord (.cons n (.cons f .nil)) (courseFieldsG ha)
def courseIndex (p : Tm g Δ Γ (CourseTy A)) (ha : Graded g Δ A .star) :
    Tm g Δ Γ CN := project p (.first _ _) (courseFieldsG ha)
def courseValues (p : Tm g Δ Γ (CourseTy A)) (ha : Graded g Δ A .star) :
    Tm g Δ Γ (.arr CN A) := project p (.next (.first _ _)) (courseFieldsG ha)

def courseStep (step : Tm g Δ Γ (arrows [CN,.arr CN A] A)) (ha : Graded g Δ A .star) :
    Tm g Δ Γ (.arr (CourseTy A) (CourseTy A)) := by
  let P:=CourseTy A
  have hP:=courseG ha
  let p : Tm g Δ (P::Γ) P:=Tm.var 0 rfl hP
  let n:=courseIndex p ha
  let old:=courseValues p ha
  let current:=((step.weak P).app n).app old
  let f : Tm g Δ (P::Γ) (.arr CN A) := by
    let k : Tm g Δ (CN::P::Γ) CN := Tm.var 0 rfl (cnGraded _ _)
    exact Tm.lam (cnGraded _ _) (chooseNumeral (numericEqualZero k (n.weak CN))
      (current.weak CN) ((old.weak CN).app k) ha)
  exact Tm.lam hP (courseMk (cnSucc n) f ha)

def courseAt (init : Tm g Δ Γ A) (step : Tm g Δ Γ (arrows [CN,.arr CN A] A))
    (n : Tm g Δ Γ CN) (ha : Graded g Δ A .star) : Tm g Δ Γ A :=
  let initial := courseMk (cn 0) (Tm.lam (cnGraded _ _) (init.weak CN)) ha
  let table:=cnIter (cnSucc n) (courseG ha) (courseStep step ha) initial
  (courseValues table ha).app n

def codeBinary (p : PR 2) (a b : Tm g Δ Γ CN) : Tm g Δ Γ CN :=
  let v : Tm g Δ Γ VTy := Tm.lam (cnGraded _ _) (cn 0)
  let c : Tm g Δ Γ CTy := Tm.lam (cnGraded _ _) (Tm.lam (cnGraded _ _) (cn 0))
  compile (embed p) v c (Fin.cases a (fun _=>b))
def codeTernary (p : PR 3) (a b c' : Tm g Δ Γ CN) : Tm g Δ Γ CN :=
  let v : Tm g Δ Γ VTy := Tm.lam (cnGraded _ _) (cn 0)
  let c : Tm g Δ Γ CTy := Tm.lam (cnGraded _ _) (Tm.lam (cnGraded _ _) (cn 0))
  compile (embed p) v c (Fin.cases a (Fin.cases b (fun _=>c')))
def consPR : PR 3 := inc (pair (.proj 0) (pair (.proj 1) (.proj 2)))
def rawCons (i a t : Tm g Δ Γ CN) : Tm g Δ Γ CN := codeTernary consPR i a t
def rawPrincipal (i a : Tm g Δ Γ CN) : Tm g Δ Γ CN := rawCons i a (cn 0)
def bitIf (b : Tm g Δ Γ CN) (yes no : Tm g Δ Γ A) (ha : Graded g Δ A .star) :=
  chooseNumeral b no yes ha
def eqIf (x y : Tm g Δ Γ CN) (yes no : Tm g Δ Γ A) (ha : Graded g Δ A .star) :=
  chooseNumeral (numericEqualZero x y) yes no ha

#print axioms courseAt
#print axioms rawCons
end NativeLongAsk.IterativeCollapseTerms
