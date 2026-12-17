import StockSetConclusion

/-! The ordinary set-induction route uses the same legal histories,
    not merely the same numerical comparator. -/
namespace Aperture.PRA.Finite.Checker.SetInduction
open Bridge Code Graded Graded.PrimitiveDescent DescentReview Object
open Expr.Native (Descent barePath bareEmbed bothPath bothEmbed readBothPath)
open Checker.Adapter
variable {M : Type} [Ops M] [Model M]

theorem allPaths (k : PR 1) :
    Derives Object.plain [] (bothPath (test k) k (localChain k) (unionChain k)) := by
  apply complete
  intro T o m a ν u
  rw [readBothPath]
  intro t
  let p := ν 0
  let y := at1 (print k) p
  let x := at1 DescentReview.Raw.close y
  have h := Expr.Native.closeFromStock y (printer k p t)
  have v := Expr.Native.packedPath Expr.Native.checkedLegal x (ν 1) (ν 2) h
  have eq : F x = at1 k p := by
    dsimp only [x,y]
    rw [closeAt,fstPair,printAt,fstPair]
  rw [eq] at v
  simpa only [Expr.Native.PathAt,localChain,unionChain,seed,closed,Expr.Native.viaAt,composed,x,y,p,
    Graded.PrimitiveDescent.localChain,Graded.PrimitiveDescent.wideChain] using v

theorem fixedPath (g : Nat) :
    Derives Object.plain [] (barePath g (test (constant g)) (localChain (constant g))) :=
  Expr.Native.barePathBy (allPaths (constant g)) g (fun _ => constE ..)

theorem fixedBundle (g : Nat) :
    Descent (Expr.Native.bareMatrix g (test (constant g)) (localChain (constant g)))
      (barePath g (test (constant g)) (localChain (constant g)))
      (bareEmbed g (test (constant g)) (localChain (constant g))) :=
  ⟨level g,fixedPath g,Expr.Native.bareEmbedBy (level g)⟩

theorem unionBundle :
    Descent (Expr.Native.bothMatrix (test Scan.grade) Scan.grade (localChain Scan.grade) (unionChain Scan.grade))
      (bothPath (test Scan.grade) Scan.grade (localChain Scan.grade) (unionChain Scan.grade))
      (bothEmbed (test Scan.grade) Scan.grade (localChain Scan.grade) (unionChain Scan.grade)) :=
  ⟨omega,allPaths _,Expr.Native.bothEmbedBy omega⟩

#print axioms allPaths
#print axioms fixedBundle
#print axioms unionBundle
end Aperture.PRA.Finite.Checker.SetInduction
