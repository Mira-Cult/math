import ParameterFreeReaders.BuchholzIDStandard
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.HighHeadCounterexample

def truth (_ : Nat) (_ : List Nat) : Bool := true
def F : Formula := .arith 0 [] true
def B : Bank where
  operators:=[F]
  positive:=by
    intro i A h
    cases i with
    | zero=>have e:A=F:=(Option.some.inj h).symm; subst A; trivial
    | succ i=>simp at h

def P : Formula := .row 0 (.num 0) true
def h₀ : StandardProof B truth [P] :=
  .closure [] 0 (.num 0) (by decide) (.arithmetic 0 [] true (by intro e; rfl))
def h₁ : StandardProof B truth [P.neg,B.closureFailure 0 F,F.at (.num 0)] :=
  .least 0 F (.num 0) (by decide)

def h : StandardProof B truth [B.closureFailure 0 F,F.at (.num 0)] :=
  .cut _ P (.weaken (by simp [Sequent.Sub]) h₀) h₁

theorem hClosed : h.compile.closed := rfl
theorem hDegree : h.compile.degree=0 := rfl
theorem hArithmetic : ∀ A∈h.compile.sequent B,A.lower 0 := by simp [h,h₀,h₁,StandardProof.compile,Proof.orientedCut,P,F,B,Proof.sequent,Formula.swapCut,Formula.neg,Formula.lower,Formula.at,Formula.subst,Bank.closureFailure,Bank.operator,Formula.replace,Formula.shiftParams,Formula.rename,Sequent.remove]
theorem hHigh : ∃ a s elig k,h.compile.expose B truth=Exposure.high 0 a s elig k := by
  refine ⟨P,.R P h₀.compile (.ax [P.neg,P]),RawIndex 0,(fun q=>.R P h₀.compile (.S 0 F [P] q)),?_⟩
  rfl

#print axioms hClosed
#print axioms hDegree
#print axioms hArithmetic
#print axioms hHigh
end ParameterFreeReaders.Buchholz.ID.HighHeadCounterexample
