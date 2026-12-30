import StockModelFirstZero
import StockModelStaticSuffix
import StockModelOriginalCompiler

/-! A successful actual earlier compiler row can be consumed under its
real saved stack without replaying any padding past its first return. -/
set_option autoImplicit false
set_option warningAsError true
namespace Aperture.PRA.StockModelCompilerChild
open Bridge Code
open StockSponsor.Static (planPR tick)
open StockModelStaticPlanTick (launch idle)
open StockModelOriginalCompiler (network quota)
open StockModelFirstZero (find)
variable {M : Type} [Ops M] [Model M]

def prog := tick network.entry network.turn
def flag : PR 2 := one first (two (iterate prog) (.proj 0) (.proj 1))

theorem flag_exact (i x : M) : at2 flag i x = F (run prog i x) := by
  unfold at2 flag
  rw [oneE,twoE,Equations.proj,Equations.proj]
  rfl

def seed (x : M) : M := launch network.entry x Z
def fetched (x : M) : M := run prog (quota x) (seed x)
def firstReturn (x : M) : M := P (find flag (seed x) (S (quota x)))

theorem exact (x : M) (done : F (fetched x) = Z) :
    firstReturn x ≤ₚ quota x ∧
    (∀ k : M, run prog (firstReturn x) (launch network.entry x k) = pairN k (at1 planPR x)) := by
  have h : at2 flag (quota x) (seed x) = Z := by rw [flag_exact]; exact done
  have f := StockModelFirstZero.first flag (seed x) (quota x) h
  change firstReturn x ≤ₚ quota x ∧ at2 flag (firstReturn x) (seed x) = Z ∧ _ at f
  have tail : run prog (firstReturn x) (seed x) =
      pairN Z (G (run prog (firstReturn x) (seed x))) := by
    have sig := f.2.1
    rw [flag_exact] at sig
    have c := (StockPairRaw.pair_eta (run prog (firstReturn x) (seed x))).symm
    rw [sig] at c
    exact c
  have final : fetched x = pairN Z (G (run prog (firstReturn x) (seed x))) := by
    apply Aperture.PRA.pad tail (idle _ _ _) f.1
  refine ⟨f.1,fun k => ?_⟩
  have result : at1 planPR x = G (run prog (firstReturn x) (seed x)) := by
    rw [StockModelOriginalCompiler.exact]
    change G (fetched x) = _
    rw [final,sndPair]
  rw [result]
  exact StockModelStaticSuffix.returns network.entry network.turn x _ _ k
    (fun j lt => by have q := f.2.2 j lt; rw [flag_exact] at q; exact q) tail

#print axioms exact
end Aperture.PRA.StockModelCompilerChild
