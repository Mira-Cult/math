import OrdinalAnalysisAdaptersPAClockReflection436.SourceGeneralizationGrounding
import OrdinalAnalysisAdaptersPAModel436.SourceGroundingPrinter

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.Signed
open Aperture.PRA Aperture.PRA.Packed Aperture.Bridge Aperture.Code
open PALogic.Spec.PA.Certificate.NumericalCheck.Model PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Aperture.PRA.Model M]

/-- The same original source frame shape used by the finite MP template:
proof, canonical formula, valuation, and retained side sequent. -/
def groundedFrame (d f e w:M):M:=pairN d (pairN f (pairN e w))
def groundedEndPR : PR 1 :=
  let a:=one second (one first second)
  let e:=one first (one second second)
  let w:=one second (one second second)
  inc (Aperture.Code.pair (positivePR (groundPR a e)) w)
def groundedGenNextPR : PR 2 :=
  let d:=one first (.proj 0)
  let e:=one first (one second (one second (.proj 0)))
  let w:=one second (one second (one second (.proj 0)))
  let x:=one (sourceFieldPR 0) d
  let q:=one (sourceFieldPR 1) d
  let c:=one (sourceChildPR 2) d
  let e' : PR 2 := .comp dynamicSetPR (Fin.cases x (Fin.cases (.proj 1) (fun _=>e)))
  Aperture.Code.pair c (Aperture.Code.pair q (Aperture.Code.pair e' w))

theorem groundedEndExact (d f e w:M):
    at1 groundedEndPR (groundedFrame d f e w)=consN (rawPos (ground (Aperture.PRA.Packed.G f) e)) w:=by
  unfold groundedEndPR groundedFrame at1 positivePR
  simp only [incE,pairE,groundPrinter,oneE,fE,gE,fstPair,sndPair,Equations.zero]
  change S (pairN (pairN Z (ground (Aperture.PRA.Packed.G (Aperture.PRA.Packed.F (Aperture.PRA.Packed.G (pairN d (pairN f (pairN e w)))))) (Aperture.PRA.Packed.F (Aperture.PRA.Packed.G (Aperture.PRA.Packed.G (pairN d (pairN f (pairN e w)))))))) (Aperture.PRA.Packed.G (Aperture.PRA.Packed.G (Aperture.PRA.Packed.G (pairN d (pairN f (pairN e w)))))))=_
  simp only [fstPair,sndPair]
  rfl

theorem groundedGenNextExact (d f e w i:M):
    at2 groundedGenNextPR (groundedFrame d f e w) i=
      groundedFrame (sourceChild 2 d) (sourceField 1 d) (setDyn (sourceField 0 d) i e) w:=by
  unfold groundedGenNextPR groundedFrame at2
  simp only [pairE,oneE,fE,gE,Equations.proj,fstPair,sndPair]
  unfold sourceChild sourceField setDyn at1 at3
  rw [Equations.comp]
  have h : (fun j:Fin 3=>eval (Fin.cases (one (sourceFieldPR 0) (one first (.proj 0))) (Fin.cases (.proj 1) (fun _=>one first (one second (one second (.proj 0))))) j) (push (pairN d (pairN f (pairN e w))) (push i Fin.elim0))) = push (eval (sourceFieldPR 0) (push d Fin.elim0)) (push i (push e Fin.elim0)) := by
    funext j;refine Fin.cases ?_ (fun j=>Fin.cases ?_ (fun j=>Fin.cases ?_ (fun j=>j.elim0) j) j) j <;> simp only [Fin.cases_zero,Fin.cases_succ,oneE,fE,gE,Equations.proj] <;> simp [push,fstPair,sndPair] <;> rfl
  rw [h]
  change pairN (eval (sourceChildPR 2) (push (Aperture.PRA.Packed.F (pairN d (pairN f (pairN e w)))) Fin.elim0)) (pairN (eval (sourceFieldPR 1) (push (Aperture.PRA.Packed.F (pairN d (pairN f (pairN e w)))) Fin.elim0)) (pairN (eval dynamicSetPR (push (eval (sourceFieldPR 0) (push d Fin.elim0)) (push i (push e Fin.elim0)))) (Aperture.PRA.Packed.G (Aperture.PRA.Packed.G (Aperture.PRA.Packed.G (pairN d (pairN f (pairN e w))))))))=_
  rw [fstPair,sndPair,sndPair,sndPair]

theorem groundedGenPremise (d f e w i:M)(h:VProof d f)
    (tag:Aperture.PRA.Packed.F (Aperture.PRA.Packed.G d)=lit 1):
    let x:=sourceField 0 d
    let q:=sourceField 1 d
    let B:=groundExcept (Aperture.PRA.Packed.G q) e x
    at1 groundedEndPR (groundedFrame d f e w)=consN (rawPos (rawAll x B)) w ∧
    principalM (rawPos (rawAll x B)) i=pv 3 (rawPos (instRaw x B i)) Z ∧
    at1 groundedEndPR (at2 groundedGenNextPR (groundedFrame d f e w) i)=
      consN (rawPos (instRaw x B i)) w:=by
  dsimp only
  obtain ⟨_,_,_,_,hg,hs⟩:=acceptedGenGrounded d f e i h tag
  rw [groundedEndExact,hg,groundedGenNextExact,groundedEndExact,←hs]
  exact ⟨rfl,principalAllPos _ _ _,rfl⟩

#print axioms groundedGenPremise
#print axioms groundedEndExact
#print axioms groundedGenNextExact
end PALogic.Spec.PA.Signed
