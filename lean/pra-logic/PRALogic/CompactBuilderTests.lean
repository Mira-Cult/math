import PRALogic.CompactBuilder
set_option autoImplicit false
namespace Aperture.PRA.Object.Certificates.Compact.BuilderTests

def identity : Checked ⟨[],.imp .bot .bot⟩ := Checked.identity [] .bot


def smallDAG : Builder Nat := do
  let r←emitRow (.refl [] .zero) []
  let same←emitRow (.refl [] .zero) []
  emitRow (.trans [] .zero .zero .zero) [r,same]

def target : Judgment := ⟨[],.eq .zero .zero⟩
#eval do
  unless (compileChecked identity).isSome do
    throw (IO.userError "Failed to import actual Checked identity proof")
  unless (produce smallDAG target).rows.length==2 do
    throw (IO.userError "Identical subproof not interned")
  unless (produce smallDAG target).check && (compileBuilder smallDAG target).isSome do
    throw (IO.userError "Compact builder output rejected")
  IO.println "Checked identity import and explicit DAG sharing accepted"

end Aperture.PRA.Object.Certificates.Compact.BuilderTests
