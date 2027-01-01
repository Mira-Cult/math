import SelectedOneRank
import ArchivePATowerCompiled

/-! Exact selected output ranks of the literal original first-order
graph-equation source compiler. This is not the external PAStock
syntax parser, whose upper result is a separate theorem. -/
set_option autoImplicit false
set_option maxHeartbeats 50000
namespace SelectedArithmetic
open Aperture Aperture.Bridge Aperture.Tier.Native.Ask
open Aperture.Pure.Online Subclock.FiniteType.Extract NativeQuery.TreeOrdinalInterpretation Ordinal
open scoped Ordinal
open OrdinalAnalysisAdaptersSelectedArithmeticSource436
open Z3Source

def selectedPARankSet (full:Bool):Set Ordinal.{0}:=
  {a | ∃ (p:PR 2)(l:Nat)(pf:Pf)(o:Reader (some l) p)(d:Nat)(h:o.install.guard≤d),
    compileFirstOrderChecked l p pf=some o ∧
    (let R:=outcome (library p) o.source (Nat.le_trans o.install.covers h) full; rank R=a)}

theorem selectedPARankUpper (full:Bool) (a:Ordinal.{0})(ha:a∈selectedPARankSet full):a<ε₀:=by
  obtain ⟨p,l,pf,o,d,h,_,he⟩:=ha
  have b:=@selectedReaderOneRank p (some l) o d h full
  exact he ▸ b

theorem selectedPARankCofinal (full:Bool) (a:Ordinal.{0})(h:a<ε₀):
  ∃ b∈selectedPARankSet full,a<b:=by
  obtain ⟨j,hj⟩:=towerCofinal a h
  obtain ⟨l,pf,o,ho⟩:=PAFirstOrder.towerPACompilerSuccess j
  let d:=o.install.guard
  have hd:o.install.guard≤d:=Nat.le_refl _
  let R:=outcome (library (towerComparator j)) o.source (Nat.le_trans o.install.covers hd) full
  have e:=@towerPAReaderExact j l pf o ho d hd
  have b:=@selectedReaderOneLower (towerComparator j) (some l) o d hd (Ordinal.type (towerLT j)) e.ge full
  have member:rank R∈selectedPARankSet full:=⟨towerComparator j,l,pf,o,d,hd,ho,rfl⟩
  exact ⟨rank R,member,hj.trans_le b⟩

#print axioms selectedPARankUpper
#print axioms selectedPARankCofinal
end SelectedArithmetic
