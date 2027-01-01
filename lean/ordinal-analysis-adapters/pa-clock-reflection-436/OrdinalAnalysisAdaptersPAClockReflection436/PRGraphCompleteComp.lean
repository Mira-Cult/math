import OrdinalAnalysisAdaptersPAClockReflection436.PRGraphCompleteSlot
/-! Converse of exact graph-composition soundness in arbitrary PRA
models: the intermediate witnesses are the actual PR term values. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
namespace PALogic.PRRepresentation.Model
open PALogic.Spec.PA PALogic.Spec.TraceEncoding
open PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.NumericSyntax.Model.General
open Aperture.PRA Aperture.PRA.Packed Aperture.Bridge
open scoped Aperture.PRA.Packed
variable {M : Type} [Ops M] [Aperture.PRA.Model M]
attribute [local instance] Classical.propDecidable
local notation "H" => General.Form.holds
local notation "V" => termValueM
local notation "E" => General.Env M

def RepresentsComplete {n:Nat} (p:PR n) (c:(Fin n→Term)→Term→Form) : Prop :=
  ∀ ts out (env:E),Aperture.PRA.eval p (fun i=>V env (ts i))=V env out→H env (c ts out)

theorem compComplete {n m : Nat} {f : PR m} {g : Fin m→PR n}
    {cf : (Fin m→Term)→Term→Form} {cg : Fin m→(Fin n→Term)→Term→Form}
    (rf : RepresentsComplete (M:=M) f cf) (rg : ∀ i,RepresentsComplete (M:=M) (g i) (cg i)) :
    RepresentsComplete (M:=M) (.comp f g) (compSyntax cf cg) := by
  intro ts out env eq
  let lo:=bound ts out
  let zs : Fin m→Term:=fun i=>.var (lo+i.val)
  let P:=cf zs out
  let Q (i : Fin m):=cg i ts (zs i)
  let vs (i : Fin m):=Aperture.PRA.eval (g i) (fun j=>V env (ts j))
  change H env (quantify lo m (.and (conjList (List.ofFn Q)) P))
  apply (quantifyExactM _ _ _ _).mpr
  refine ⟨vs,(andH _ _ _).mpr ⟨?_,?_⟩⟩
  · apply (conjListH _ _).mpr
    intro q hq
    obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hq
    apply rg i
    simp only [zs,readAssignM,evalAssignM env lo vs _ (boundArg ts out _),vs]
  · apply rf
    simp only [zs,readAssignM,evalAssignM env lo vs out (boundOut ts out)]
    rw [Equations.comp] at eq
    exact eq

#print axioms compComplete
end PALogic.PRRepresentation.Model
