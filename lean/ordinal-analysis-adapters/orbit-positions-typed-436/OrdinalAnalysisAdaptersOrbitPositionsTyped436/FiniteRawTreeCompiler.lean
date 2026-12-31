import OrdinalAnalysisAdaptersOrbitPositionsTyped436.CollapseFoldTerms
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.IterativeExistentials
set_option autoImplicit false
namespace NativeLongAsk.IterativeCollapseTerms
open OrderPotential OrderFormation OrderGradedTyping IterativeCollapseTypes
open NativeLongAsk.ParametricPR.Typed (cn cnIter cnSucc compile VTy CTy)
open NativeLongAsk.ParametricPR (embed)
open Aperture.Bridge
open Aperture.Code
variable {g : Nat} {Δ : List Kind} {Γ : List Ty}

/-- Finite code projection, evaluated by the verified pure numerical
compiler; no external integer interpreter is embedded. -/
def codeUnary (p : PR 1) (n : Tm g Δ Γ CN) : Tm g Δ Γ CN :=
  let v : Tm g Δ Γ VTy := Tm.lam (cnGraded _ _) (cn 0)
  let c : Tm g Δ Γ CTy := Tm.lam (cnGraded _ _) (Tm.lam (cnGraded _ _) (cn 0))
  compile (embed p) v c (fun _=>n)

def nodeTagPR : PR 1 := one first (one pred (.proj 0))
def nodeArgPR : PR 1 := one first (one second (one pred (.proj 0)))
def nodeTailPR : PR 1 := one second (one second (one pred (.proj 0)))

/-- Extract and lift the requested collapsed coordinate from the actual
existential package. Hidden P/A types remain under the receiver binders. -/
def collapseAt (u : Tm g Δ Γ U) (cmp : Tm g Δ Γ CTy)
    (j : Tm g Δ Γ CN) (a : Tm g Δ Γ L) : Tm g Δ Γ L := by
  let w := (collapseFold a cmp).app j
  let D := ScopeD Δ
  let C := ScopeC Γ
  let mt:=wPackageTerm g Δ Γ
  let m:=wPackage g Δ Γ
  let hp:=wPKind g Δ
  let ha:=wAKind g Δ
  let z := (m.extract.app (intoWBody j)).app (wApply (intoWBody w) mt hp ha)
  let body : Tm g D C L := (liftPackage mt hp ha).app z
  exact uUnpack u (receiverAbs body) (LG _ _)

/-- The raw-code recurrence interprets zero as zero and a list head by
collapsing its already stored argument, then adding the already stored
tail. The table only has smaller code entries when this is invoked. -/
def rawTreeEntry (u : Tm g Δ Γ U) (cmp : Tm g Δ Γ CTy)
    (n : Tm g Δ Γ CN) (table : Tm g Δ Γ (.arr CN L)) : Tm g Δ Γ L :=
  let j:=codeUnary nodeTagPR n
  let a:=table.app (codeUnary nodeArgPR n)
  let t:=table.app (codeUnary nodeTailPR n)
  chooseNumeral n lZero (lAdd (collapseAt u cmp j a) t) (LG _ _)

def RawTable : Ty := record [CN,.arr CN L]
theorem rawTableFieldsG (g : Nat) (Δ : List Kind) : ∀ a ∈ [CN,.arr CN L], Graded g Δ a .star := by
  intro a h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact cnGraded _ _
  · exact .arr (cnGraded _ _) (LG _ _)
theorem rawTableG (g : Nat) (Δ : List Kind) : Graded g Δ RawTable .star := recordG (rawTableFieldsG _ _)
def rawTableMk (n : Tm g Δ Γ CN) (f : Tm g Δ Γ (.arr CN L)) : Tm g Δ Γ RawTable :=
  mkRecord (.cons n (.cons f .nil)) (rawTableFieldsG _ _)
def rawTableIndex (p : Tm g Δ Γ RawTable) : Tm g Δ Γ CN :=
  project p (.first _ _) (rawTableFieldsG _ _)
def rawTableValues (p : Tm g Δ Γ RawTable) : Tm g Δ Γ (.arr CN L) :=
  project p (.next (.first _ _)) (rawTableFieldsG _ _)

/-- One finite course-of-values table update, executed as an ordinary
pure typed lambda. At index n it installs the actual raw-entry recurrence
and retains all earlier table positions. -/
def rawTableStep (u : Tm g Δ Γ U) (cmp : Tm g Δ Γ CTy) : Tm g Δ Γ (.arr RawTable RawTable) := by
  let p : Tm g Δ (RawTable::Γ) RawTable:=Tm.var 0 rfl (rawTableG _ _)
  let n:=rawTableIndex p
  let old:=rawTableValues p
  let value:=rawTreeEntry (u.weak RawTable) (cmp.weak RawTable) n old
  let next : Tm g Δ (RawTable::Γ) (.arr CN L) := by
    let k : Tm g Δ (CN::RawTable::Γ) CN := Tm.var 0 rfl (cnGraded _ _)
    exact Tm.lam (cnGraded _ _) (chooseNumeral (numericEqualZero k (n.weak CN))
      (value.weak CN) ((old.weak CN).app k) (LG _ _))
  exact Tm.lam (rawTableG _ _) (rawTableMk (cnSucc n) next)

/-- Pure typed interpretation of arbitrary finite raw term codes by
ordinary Church iteration at a fixed proper table type. The numerical
code determines the number of steps, not an unbounded recursive call. -/
def finiteRawTree (u : Tm g Δ Γ U) (cmp : Tm g Δ Γ CTy) (code : Tm g Δ Γ CN) : Tm g Δ Γ L :=
  let init := rawTableMk (cn 0) (Tm.lam (cnGraded _ _) lZero)
  let table := cnIter (cnSucc code) (rawTableG _ _) (rawTableStep u cmp) init
  (rawTableValues table).app code

#print axioms collapseAt
#print axioms rawTableStep
#print axioms finiteRawTree
end NativeLongAsk.IterativeCollapseTerms
