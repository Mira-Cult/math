import OrdinalAnalysisAdaptersOrbitPositionsTyped436.RawCoverTerms
set_option autoImplicit false
namespace NativeLongAsk.IterativeCollapseTerms
open OrderPotential OrderFormation OrderGradedTyping IterativeCollapseTypes
open NativeLongAsk.ParametricPR.Typed (VTy CTy)
variable {g : Nat} {Δ : List Kind} {Γ : List Ty}

/-- Concrete implementation of the opaque proper index type: two endpoint
labels, validity and strict comparison functions, and a coherent
decoration lookup. None of these fields refers recursively to IndexTy. -/
def IndexFields : List Ty := [CN,CN,VTy,CTy,IndexFn]
def IndexTy : Ty := record IndexFields

theorem indexFieldsG (g : Nat) (Δ : List Kind) :
    ∀ a∈IndexFields, Graded g Δ a .star := by
  intro a h
  simp only [IndexFields,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl
  · exact cnGraded _ _
  · exact cnGraded _ _
  · exact .arr (cnGraded _ _) (cnGraded _ _)
  · exact .arr (cnGraded _ _) (.arr (cnGraded _ _) (cnGraded _ _))
  · exact indexFnG _ _
theorem indexTyG (g : Nat) (Δ : List Kind) : Graded g Δ IndexTy .star := recordG (indexFieldsG _ _)

structure IndexView (g : Nat) (Δ : List Kind) (Γ : List Ty) where
  bottom : Tm g Δ Γ CN
  top : Tm g Δ Γ CN
  mask : Tm g Δ Γ VTy
  cmp : Tm g Δ Γ CTy
  lookup : Tm g Δ Γ IndexFn

def IndexView.pack (v : IndexView g Δ Γ) : Tm g Δ Γ IndexTy :=
  mkRecord (.cons v.bottom (.cons v.top (.cons v.mask (.cons v.cmp (.cons v.lookup .nil))))) (indexFieldsG _ _)
def IndexView.unpack (t : Tm g Δ Γ IndexTy) : IndexView g Δ Γ :=
  let h:=indexFieldsG g Δ
  ⟨project t (.first _ _) h,project t (.next (.first _ _)) h,
    project t (.next (.next (.first _ _))) h,
    project t (.next (.next (.next (.first _ _)))) h,
    project t (.next (.next (.next (.next (.first _ _))))) h⟩

def IndexView.weak (v : IndexView g Δ Γ) (A : Ty) : IndexView g Δ (A::Γ) :=
  ⟨v.bottom.weak A,v.top.weak A,v.mask.weak A,v.cmp.weak A,v.lookup.weak A⟩
def IndexView.weaken (v : IndexView g Δ Γ) (l : List Ty) : IndexView g Δ (l++Γ) :=
  ⟨weakenPrefix v.bottom l,weakenPrefix v.top l,weakenPrefix v.mask l,weakenPrefix v.cmp l,weakenPrefix v.lookup l⟩

#print axioms indexTyG
#print axioms IndexView.pack
#print axioms IndexView.unpack
end NativeLongAsk.IterativeCollapseTerms
