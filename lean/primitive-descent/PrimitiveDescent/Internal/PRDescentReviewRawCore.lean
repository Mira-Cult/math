import PrimitiveDescent.Internal.PRDescentReviewScanCore
import PrimitiveDescent.Internal.PRDescentReviewLiteral
import PrimitiveDescent.Internal.PRDescentNumericalCore

/-! Discharge the seed-compiler premise. In the raw 0=1 adapter the closed
    cut subtrees are assembled from small syntax tags, not unary constants
    of the large encoded proof numbers. -/
namespace DescentReview.Raw
open Z3Source Aperture.Bridge Aperture.Batch Aperture.Graded Aperture.Graded.PrimitiveDescent
open Aperture.Code (E unary pair one left right constant)
open Walk (proof input buildCode arg via)
open Q (pLit fLit lit fail)

theorem builds : Builds buildCode := fun _ _ h => Walk.buildSpec h

def fill (x : E) :=
  lit 9 (fLit oz) (lit 9 (fLit zo)
    (lit 8 (constant 1) (lit 4 (fLit oz) x fail) fail) (pLit turn)) (pLit deny)
def close : E := pair (left arg) (fill (right arg))

theorem close_ok (g : Nat) (p : Pf) :
    unary close (input g p) = input g (close01 p) := by
  simp only [close,fill,clock_code,input,close01,close10,proof]

def run01 := via buildCode close
def minSeed := via run01 Scan.inputAtMin

def local01 := Encoded.compose Encoded.fixed run01
def wide01 := Encoded.compose Encoded.allGrades run01
def least01 := Encoded.compose Encoded.fixed minSeed
def union01 := Encoded.compose Encoded.allGrades minSeed

theorem seed_ok {p : Pf} {g : Nat} (h : infer (Ctx.empty (g+2)) p = some ⟨[],[zo]⟩) :
    unary run01 (input g p) = Syntax.startSeed g (close01 p) := by
  rw [run01,Walk.oneE,close_ok,Walk.buildSpec (close01_ok h)]

def z2Chain01 := Encoded.compose local01 (pair (constant 0) arg)
end DescentReview.Raw
