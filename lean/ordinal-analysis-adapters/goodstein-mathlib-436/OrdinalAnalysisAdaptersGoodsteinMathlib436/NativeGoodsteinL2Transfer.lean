import OrdinalAnalysisAdaptersGoodsteinMathlib436.NativeGoodsteinDomainCut
import PRAL2Bridge.PRAProgramsModelTransfer

/-! The exact original PRA proofs transfer to ordinary L2
primitive-recursive graph formulas. No new graph-representation premise. -/
set_option autoImplicit false
set_option warningAsError true
namespace OrdinalProperties.Goodstein
open Aperture Bridge Code
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open scoped Aperture.PRA.Packed
open Aperture.PRA.Object
open BeeperPA.Ordinal.Coding BeeperPA.Ordinal.Coding.Model
open OrdinalProperties.Goodstein.Model OrdinalProperties.Goodstein.Coded

def graphDescentMatrix : Fm :=
  .imp (.neg (.eq (runTm (.var 0) (.var 1)) .zero))
    (.imp (.eq (markerTm (.var 0) (.var 1)) (.var 2))
      (.imp (.eq (markerTm (.var 0) (.succ (.var 1))) (.var 3))
        (.eq (Tm.two rawLess (.var 3) (.var 2)) (.succ .zero))))

def graphAlphabetMatrix : Fm :=
  .imp (.eq (markerTm (.var 0) (.var 1)) (.var 2))
    (.eq (Tm.two domainCode (.succ (.succ (.var 0))) (.var 2)) (.succ .zero))

theorem graphDescentDerives:Derives plain [] graphDescentMatrix:=by
  apply complete
  intro M _ _ _ ν _
  simp only [graphDescentMatrix,Fm.holds,Fm.holdsNeg,runTm,markerTm,Tm.valTwo,Tm.valSucc,Tm.valZero,Tm.val]
  rw [sourceRunModel]
  intro nz a b
  rw [←a,←b]
  exact runMarkerDescent _ _ nz

theorem graphAlphabetDerives:Derives plain [] graphAlphabetMatrix:=by
  apply complete
  intro M _ _ _ ν _
  simp only [graphAlphabetMatrix,Fm.holds,markerTm,Tm.valTwo,Tm.valSucc,Tm.valZero,Tm.val]
  intro a
  rw [←a]
  exact markerDomain _ _

end OrdinalProperties.Goodstein
namespace OrdinalProperties.Goodstein.Coded
open L2Logic.L2 L2Logic.ACA0.Context PALogic.Spec.PA PALogic.PRRepresentation
open Aperture.Bridge
open Aperture.PRA.Object (Tm Fm)
open BeeperPA.Ordinal.Coding
variable {T : L2Logic.L2.Form→Prop} {Γ:List L2Logic.L2.Form}

theorem twoEqRead (f:PR 2)(v w u:Tm)(ρ:Nat→Term)(a b c:Term)
    (av:D T Γ (termGraph v ρ a))(bw:D T Γ (termGraph w ρ b))(cu:D T Γ (termGraph u ρ c)) :
    D T Γ (translate ρ (.eq (Tm.two f v w) u)) ↔ D T Γ (graph f (v2 a b) c):=by
  apply translateOpEqValues _ _ _ _ _ _ ?_ cu
  intro i
  exact Fin.cases av (fun j=>Fin.cases bw (fun z=>Fin.elim0 z) j) i

theorem sourceGraphDescent (ρ:Nat→Term)
    (nz:D T Γ (.neg (graph sourceRunProgram (v2 (ρ 0) (ρ 1)) .zero)))
    (cur:D T Γ (graph markerProgram (v2 (ρ 0) (ρ 1)) (ρ 2)))
    (next:D T Γ (graph markerProgram (v2 (ρ 0) (.succ (ρ 1))) (ρ 3))) :
    D T Γ (graph rawLess (v2 (ρ 3) (ρ 2)) (.num 1)):=by
  have vars (i:Nat):D T Γ (termGraph (.var i) ρ (ρ i)):=(termVar i ρ (ρ i) Γ).mpr (eqRefl _)
  have succ (i:Nat):D T Γ (termGraph (.succ (.var i)) ρ (.succ (ρ i))):=termSuccGraph ρ (.var i) (ρ i) (vars i)
  have zero:D T Γ (termGraph .zero ρ .zero):=termZeroGraph _
  have one:D T Γ (termGraph (.succ .zero) ρ (.num 1)):=termSuccGraph ρ .zero .zero zero
  have h := praLiteralTransfer (T:=T) graphDescentDerives ρ
  change D T [] (.imp (.imp (translate ρ (.eq (runTm (.var 0) (.var 1)) .zero)) .bot)
    (.imp (translate ρ (.eq (markerTm (.var 0) (.var 1)) (.var 2)))
      (.imp (translate ρ (.eq (markerTm (.var 0) (.succ (.var 1))) (.var 3)))
        (translate ρ (.eq (Tm.two rawLess (.var 3) (.var 2)) (.succ .zero)))))) at h
  have nz' : D T Γ (.neg (translate ρ (.eq (runTm (.var 0) (.var 1)) .zero))) := by
    let H:=under T Γ
    apply H.mp (H.contrapos (introImp ?_)) nz
    let Δ:=Γ++[translate ρ (.eq (runTm (.var 0) (.var 1)) .zero)]
    have ext:∀ q∈Γ,q∈Δ:=fun q h=>List.mem_append_left _ h
    exact (twoEqRead sourceRunProgram _ _ _ ρ _ _ _ (weaken (vars 0) ext) (weaken (vars 1) ext) (weaken zero ext)).mp (hyp (by simp [Δ,runTm]))
  have nzBot : D T Γ (.imp (translate ρ (.eq (runTm (.var 0) (.var 1)) .zero)) .bot) :=
    (under T Γ).mp ((under T Γ).ex_falso _ _) nz'
  have cu: D T Γ (translate ρ (.eq (markerTm (.var 0) (.var 1)) (.var 2))) :=
    (twoEqRead markerProgram _ _ _ ρ _ _ _ (vars 0) (vars 1) (vars 2)).mpr cur
  have ne: D T Γ (translate ρ (.eq (markerTm (.var 0) (.succ (.var 1))) (.var 3))) :=
    (twoEqRead markerProgram _ _ _ ρ _ _ _ (vars 0) (succ 1) (vars 3)).mpr next
  exact (twoEqRead rawLess _ _ _ ρ _ _ _ (vars 3) (vars 2) one).mp
    (mp (mp (mp (weaken h (by simp)) nzBot) cu) ne)

theorem sourceGraphAlphabet (ρ:Nat→Term)
    (cur:D T Γ (graph markerProgram (v2 (ρ 0) (ρ 1)) (ρ 2))):
    D T Γ (graph domainCode (v2 (.succ (.succ (ρ 0))) (ρ 2)) (.num 1)):=by
  have vars (i:Nat):D T Γ (termGraph (.var i) ρ (ρ i)):=(termVar i ρ (ρ i) Γ).mpr (eqRefl _)
  have succ2:D T Γ (termGraph (.succ (.succ (.var 0))) ρ (.succ (.succ (ρ 0)))):=
    termSuccGraph ρ (.succ (.var 0)) (.succ (ρ 0)) (termSuccGraph ρ (.var 0) (ρ 0) (vars 0))
  have one:D T Γ (termGraph (.succ .zero) ρ (.num 1)):=termSuccGraph ρ .zero .zero (termZeroGraph _)
  have h:=praLiteralTransfer (T:=T) graphAlphabetDerives ρ
  change D T [] (.imp (translate ρ (.eq (markerTm (.var 0) (.var 1)) (.var 2)))
    (translate ρ (.eq (Tm.two domainCode (.succ (.succ (.var 0))) (.var 2)) (.succ .zero)))) at h
  have cu: D T Γ (translate ρ (.eq (markerTm (.var 0) (.var 1)) (.var 2))) :=
    (twoEqRead markerProgram _ _ _ ρ _ _ _ (vars 0) (vars 1) (vars 2)).mpr cur
  exact (twoEqRead domainCode _ _ _ ρ _ _ _ succ2 (vars 2) one).mp (mp (weaken h (by simp)) cu)

#print axioms graphDescentDerives
#print axioms graphAlphabetDerives
#print axioms sourceGraphDescent
#print axioms sourceGraphAlphabet
end OrdinalProperties.Goodstein.Coded
