import SelectedCompilerRank
import SelectedTowerOrder
import SelectedOneRank

set_option autoImplicit false
set_option maxHeartbeats 50000
namespace SelectedArithmetic
open Aperture Aperture.Bridge Aperture.Tier.Native.Ask
open Aperture.Pure.Online Subclock.FiniteType.Extract NativeQuery.TreeOrdinalInterpretation Ordinal
open scoped Ordinal
open OrdinalAnalysisAdaptersSelectedArithmeticSource436
open Z3Source

theorem towerCompilerSuccess (j:Nat):∃ (pf:Pf) (o:FiniteReader (towerComparator j)),
    compileACAComputedChecked (towerComparator j) pf=some o:=by
  obtain ⟨pf,h⟩:=towerOriginalAdmission j
  have hs: (compileACAComputedChecked (towerComparator j) pf).isSome=true:=(compileACAComputedChecked_spec _ _).mpr h
  obtain ⟨o,e⟩:=Option.isSome_iff_exists.mp hs
  exact ⟨pf,o,e⟩

def selectedACARankSet (full:Bool):Set Ordinal.{0}:=
  {a | ∃ (p:PR 2)(pf:Pf)(o:FiniteReader p)(d:Nat)(h:o.2.install.guard≤d),
    compileACAComputedChecked p pf=some o ∧
    (let R:=outcome (library p) o.2.source (Nat.le_trans o.2.install.covers h) full; rank R=a)}

theorem selectedACARankUpper (full:Bool) (a:Ordinal.{0})(ha:a∈selectedACARankSet full):a<ε₀:=by
  obtain ⟨p,pf,o,d,h,_,he⟩:=ha
  have b:=@selectedReaderOneRank p (some o.1) o.2 d h full
  exact he ▸ b

theorem selectedACARankCofinal (full:Bool) (a:Ordinal.{0})(h:a<ε₀):
  ∃ b∈selectedACARankSet full,a<b:=by
  obtain ⟨j,hj⟩:=towerCofinal a h
  obtain ⟨pf,o,ho⟩:=towerCompilerSuccess j
  let d:=o.2.install.guard
  have hd:o.2.install.guard≤d:=Nat.le_refl _
  let R:=outcome (library (towerComparator j)) o.2.source (Nat.le_trans o.2.install.covers hd) full
  have e:=@towerACAReaderExact j pf o ho d hd
  have b:=@selectedReaderOneLower (towerComparator j) (some o.1) o.2 d hd (Ordinal.type (towerLT j)) e.ge full
  have member:rank R∈selectedACARankSet full:=⟨towerComparator j,pf,o,d,hd,ho,rfl⟩
  exact ⟨rank R,member,hj.trans_le b⟩

#print axioms selectedACARankCofinal
#print axioms selectedACARankUpper
end SelectedArithmetic
