import OrdinalAnalysisAdaptersOrbitPositionsTyped436.CourseTables
set_option autoImplicit false
namespace NativeLongAsk.IterativeCollapseTerms
open OrderPotential OrderFormation OrderGradedTyping IterativeCollapseTypes
open NativeLongAsk.ParametricPR.Typed (cn)
variable {g : Nat} {Δ : List Kind} {Γ : List Ty}

/-- The finite descriptor read from a decorated J value: actual tag,
kind (zero/successor/limit = 0/1/2), predecessor, limit child selector,
and its strict-cover function. All fields are pure proper types. -/
def DescFields : List Ty := [CN,CN,CN,.arr CN CN,.arr CN CN]
def Desc : Ty := record DescFields
theorem descFieldsG (g : Nat) (Δ : List Kind) :
    ∀ a ∈ DescFields, Graded g Δ a .star := by
  intro a h
  simp only [DescFields,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl <;> first | exact cnGraded _ _ | exact .arr (cnGraded _ _) (cnGraded _ _)
theorem descG (g : Nat) (Δ : List Kind) : Graded g Δ Desc .star := recordG (descFieldsG _ _)
def descMk (tag k prev : Tm g Δ Γ CN) (child cover : Tm g Δ Γ (.arr CN CN)) : Tm g Δ Γ Desc :=
  mkRecord (.cons tag (.cons k (.cons prev (.cons child (.cons cover .nil))))) (descFieldsG _ _)
def descTag (d : Tm g Δ Γ Desc) : Tm g Δ Γ CN := project d (.first _ _) (descFieldsG _ _)
def descKind (d : Tm g Δ Γ Desc) : Tm g Δ Γ CN := project d (.next (.first _ _)) (descFieldsG _ _)
def descPrev (d : Tm g Δ Γ Desc) : Tm g Δ Γ CN := project d (.next (.next (.first _ _))) (descFieldsG _ _)
def descChildren (d : Tm g Δ Γ Desc) : Tm g Δ Γ (.arr CN CN) := project d (.next (.next (.next (.first _ _)))) (descFieldsG _ _)
def descCover (d : Tm g Δ Γ Desc) : Tm g Δ Γ (.arr CN CN) := project d (.next (.next (.next (.next (.first _ _))))) (descFieldsG _ _)
def zeroFn : Tm g Δ Γ (.arr CN CN) := Tm.lam (cnGraded _ _) (cn 0)

def tagDescriptor (j : Tm g Δ Γ J) : Tm g Δ Γ Desc := by
  let R:=Desc
  have hR:=descG g Δ
  let zero : Tm g Δ Γ (.arr CN R) :=
    Tm.lam (cnGraded _ _) (descMk (Tm.var 0 rfl (cnGraded _ _)) (cn 0) (cn 0) zeroFn zeroFn)
  let succ : Tm g Δ Γ (arrows [CN,R] R) :=
    Tm.lam (cnGraded _ _) (Tm.lam hR (descMk (Tm.var 1 rfl (cnGraded _ _)) (cn 1)
      (descTag (Tm.var 0 rfl hR)) zeroFn zeroFn))
  let limit : Tm g Δ Γ (arrows [CN,.arr CN CN,.arr CN R] R) := by
    let K:=Ty.arr CN CN
    let F:=Ty.arr CN R
    have hK:=Graded.arr (cnGraded g Δ) (cnGraded g Δ)
    have hF:=Graded.arr (cnGraded g Δ) hR
    let C:=F::K::CN::Γ
    let tag : Tm g Δ C CN:=Tm.var 2 rfl (cnGraded _ _)
    let cover : Tm g Δ C K:=Tm.var 1 rfl hK
    let child : Tm g Δ C F:=Tm.var 0 rfl hF
    let seq : Tm g Δ C K:=Tm.lam (cnGraded _ _) (descTag ((child.weak CN).app (Tm.var 0 rfl (cnGraded _ _))))
    exact Tm.lam (cnGraded _ _) (Tm.lam hK (Tm.lam hF (descMk tag (cn 2) (cn 0) seq cover)))
  exact jFold j hR (.cons zero (.cons succ (.cons limit .nil)))

#print axioms tagDescriptor
end NativeLongAsk.IterativeCollapseTerms
