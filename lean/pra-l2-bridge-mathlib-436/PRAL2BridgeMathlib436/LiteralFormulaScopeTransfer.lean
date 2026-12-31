import PRAL2BridgeMathlib436.LiteralFormulaScopeGuard
import PRAL2BridgeMathlib436.LiteralDistributionRows

/-! Literal L2 readback of all-model scope guards. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.CodedOmega.Literal.L2Transfer
open L2Logic.L2 L2Logic.ACA0.Context L2Logic.Arithmetized PALogic.Spec.PA PALogic.PRRepresentation Aperture.Bridge Aperture.Code
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open scoped Aperture.PRA.Packed
open ModelArithmetic LogicCommon.Hilbert
variable {T : L2.Form→Prop} {Γ : List L2.Form}
attribute [local instance] Classical.propDecidable

def scopeArgs (p a b c d : Term) : Fin 5→Term := Fin.cases d (Fin.cases c (Fin.cases b (Fin.cases a (Fin.cases p Fin.elim0))))
def scopeMain : PR 5 := scopeGuard (.proj 4) (.proj 3) (.proj 2) (.proj 1) (.proj 0)

def scopePrograms {k : Nat} (p a b c d : PR k) : Fin 5→PR k :=
  Fin.cases d (Fin.cases c (Fin.cases b (Fin.cases a (Fin.cases p Fin.elim0))))

theorem scopeGuardComposeIff {M : Type} {k : Nat} (p a b c d : PR k) (xs : Fin k→M) [Ops M] [Model M] :
    eval (.comp scopeMain (scopePrograms p a b c d)) xs=O ↔ eval (scopeGuard p a b c d) xs=O := by
  rw [Equations.comp,scopeMain,scopeGuardIff,scopeGuardIff]
  simp only [Equations.proj]
  rfl

theorem scopeGuardValue {k : Nat} (p a b c d : PR k) (ts : Fin k→Term) (pv av bv cv dv : Term)
    (dp:D T Γ (graph p ts pv)) (da:D T Γ (graph a ts av)) (db:D T Γ (graph b ts bv))
    (dc:D T Γ (graph c ts cv)) (dd:D T Γ (graph d ts dv)) :
    D T Γ (graph (scopeGuard p a b c d) ts (.num 1)) ↔ D T Γ (graph scopeMain (scopeArgs pv av bv cv dv) (.num 1)) := by
  let gs:=scopePrograms p a b c d
  have read:=graphCompValues scopeMain gs ts (scopeArgs pv av bv cv dv) (.num 1) (by
    intro i
    refine Fin.cases dd (fun j=>Fin.cases dc (fun l=>Fin.cases db (fun m=>Fin.cases da (fun n=>Fin.cases dp (fun r=>Fin.elim0 r) n) m) l) j) i)
  constructor
  · intro h
    apply read.mp
    exact graphFromModelPredicateImp _ _ (fun M _ _ xs=> (scopeGuardComposeIff (M:=M) p a b c d xs).mpr) ts h
  · intro h
    exact graphFromModelPredicateImp _ _ (fun M _ _ xs=> (scopeGuardComposeIff (M:=M) p a b c d xs).mp) ts (read.mpr h)

theorem scopeTagSplit (ts : Fin 5→Term)
    (h : D T Γ (graph scopeMain ts (.num 1))) (goal:L2.Form)
    (cases : ∀ t<7,D T (Γ++[graph (formTagTest (.proj 4 : PR 5) t) ts (.num 1)]) goal) : D T Γ goal := by
  let ps := (List.range 7).map (formTagTest (.proj 4 : PR 5))
  refine graphFiniteCaseSplit scopeMain ps ?_ ts h goal ?_
  · intro M _ _ xs hh
    have hvalid:formHeightM (xs 4)≠Z:=by simpa only [Equations.proj] using ((scopeGuardIff (.proj 4 : PR 5) (.proj 3) (.proj 2) (.proj 1) (.proj 0) xs).mp hh).1
    obtain ⟨i,hi,ht⟩:=validTagFinite _ hvalid
    refine ⟨formTagTest (.proj 4) i,?_,?_⟩
    · exact List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩
    · apply (formTagTestIff _ _ _).mpr
      rw [Equations.proj];exact ht
  · intro f hf
    obtain ⟨i,hi,rfl⟩:=List.mem_map.mp hf
    exact cases i (List.mem_range.mp hi)

#print axioms scopeGuardValue
#print axioms scopeTagSplit
end L2Logic.CodedOmega.Literal.L2Transfer
