import StockProvability.ModusPonens
import StockProvability.RawProofTools

namespace StockProvability.RawUniversal
open Aperture.Bridge Aperture.Code Aperture.PRA
open Aperture.PRA.Finite.Checker Aperture.PRA.Finite.Printer
open Aperture.Graded.PrimitiveDescent
open Z3Source (Pf Fm)
open StockProvability.Checker StockProvability.Logic
open StockProvability.LiteralEvaluation StockProvability.RawProofTools
noncomputable section
variable {M : Type} [Ops M] [Model M]

/-- A fixed theorem of the standard source syntax yields the literal
canonical code of an accepted proof in any arithmetic model. -/
def fixed (g : Nat) (a : Sentence (g+2)) (h : Prov a) :
    Checked (initEnv (lit (g+2) : M)) Z (single (lit (Walk.form a.form))) := by
  let p := Classical.choose h
  have hp := Classical.choose_spec h
  have e := StockProvability.Checker.checked g a p hp
  have q := unaryLiteral (M:=M) (checker g a) (Walk.proof p)
  rw [e] at q
  obtain ⟨rec,inf⟩ := (StockProvability.ModusPonens.accepted g a _).mp q
  exact ⟨lit (Walk.proof p),rec,inf⟩

def impLeft {c ant suc a b : M}
    (p : Checked c ant (consN a suc)) (q : Checked c (consN b ant) suc) :
    Checked c (consN (bin 4 a b) ant) suc where
  code := nodeN (lit 12) Z p.code q.code
  canonical := by
    rw [shape (t:=12) (by decide) (by decide),ite_eq_left (by decide),ite_eq_left (by decide)]
    exact ⟨rfl,p.canonical,q.canonical⟩
  checked := by
    apply (rule12 ..).mpr
    simp only [p.checked,q.checked,L,R,predS,fstPair,sndPair,headCons,tailCons]
    exact ⟨Equations.nz _,Equations.nz _,Equations.nz _,Equations.nz _,trivial,trivial,trivial⟩

/-- Arbitrary raw coded implication elimination. -/
def mp {c a b : M}
    (canB : normF b=b) (wfB : wfM c b≠Z)
    (canImp : normF (bin 4 a b)=bin 4 a b) (wfImp : wfM c (bin 4 a b)≠Z)
    (p : Checked c Z (single (bin 4 a b))) (q : Checked c Z (single a)) :
    Checked c Z (single b) :=
  cut _ canImp wfImp (appendRight _ canB wfB p)
    (impLeft (appendRight _ canB wfB q) (id _ _ canB wfB))

#print axioms fixed
#print axioms mp
end
end StockProvability.RawUniversal
