import SerializedRosterExact
import ClockSyntaxPR
import WideSyntaxPR
import LocalMasterSelector

namespace NativeQuery.SerialCutSyntax
open Aperture.ComputabilityBridge.SerializedComparator
open Aperture Aperture.Bridge Aperture.Batch Aperture.KB Aperture.Code
open Aperture.Graded.PrimitiveDescent.Index
open Aperture.ComputabilityBridge
open FiniteOrderAnalysis.HenkinOrderClosure
open FiniteOrderAnalysis.MasterGradePositions
set_option maxRecDepth 5000
attribute [local irreducible] serial Aperture.Batch.encode Aperture.Code.first Aperture.Code.second Graded.Code.program Graded.Wide.program Graded.Wide.literal Graded.Wide.literalValid
def specialTagged (base : Nat) (ps : List (Nat × Nat)) : Nat :=
  taggedG (serial first) (serial second) base ps
theorem specialTaggedExact (base : PR 2) (ps : List (Nat × PR 2)) :
    specialTagged (serial base) (ps.map fun a=>(a.1,serial a.2))=serial (taggedSum first second base ps) :=
  taggedGExact first second base ps
-- This is a definitional specialization of the generic fold; the
-- two expressions use the identical serialized constructor operations.
theorem specialTaggedPR : Primrec₂ specialTagged := taggedSPR
def baseCut : PR 2 := paddedCut (Graded.Code.program 0 0) .zero

def fixedRoster (g d : Nat) := (List.range (d+1)).map fun i=>(i+1,serial (Graded.Code.program g i))
def masterRoster (g d : Nat) :=
  ((List.range g).map fun h=>(h+1,serial (Graded.Wide.program h)))++
  ((List.range (d+1)).map fun i=>(g+1+i,serial (Graded.Code.program g i)))

theorem fixedRosterPR : Primrec₂ fixedRoster :=
  Primrec.list_map (Primrec.list_range.comp (Primrec.succ.comp Primrec.snd))
    (Primrec.to₂ (Primrec.pair (Primrec.succ.comp Primrec.snd)
      (syn_program (fun a : (Nat × Nat) × Nat=>a.1.1) Prod.snd (Primrec.fst.comp Primrec.fst) Primrec.snd)))

theorem masterRosterPR : Primrec₂ masterRoster :=
  Primrec.list_append.comp
    (Primrec.list_map (Primrec.list_range.comp Primrec.fst)
      (Primrec.to₂ (Primrec.pair (Primrec.succ.comp Primrec.snd) (wide_program (fun a : (Nat × Nat) × Nat=>a.2) Primrec.snd))))
    (Primrec.list_map (Primrec.list_range.comp (Primrec.succ.comp Primrec.snd))
      (Primrec.to₂ (Primrec.pair (Primrec.nat_add.comp (Primrec.succ.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd)
        (syn_program (fun a : (Nat × Nat) × Nat=>a.1.1) Prod.snd (Primrec.fst.comp Primrec.fst) Primrec.snd))))

def fixedPrefix (g d : Nat) := specialTagged (serial baseCut) (fixedRoster g d)
def masterPrefix (g d : Nat) := specialTagged (serial baseCut) (masterRoster g d)

theorem fixedPrefixPR : Primrec₂ fixedPrefix := specialTaggedPR.comp (Primrec.const _) fixedRosterPR
theorem masterPrefixPR : Primrec₂ masterPrefix := specialTaggedPR.comp (Primrec.const _) masterRosterPR

theorem fixedPrefixExact (g d : Nat) : fixedPrefix g d=serial (GradeRankSelector.prefixCode g d) := by
  unfold fixedPrefix fixedRoster GradeRankSelector.prefixCode baseCut
  rw [←specialTaggedExact]
  congr 1
  apply List.ext_getElem
  · simp
  · intros; simp [List.map_map]
theorem masterPrefixExact (g d : Nat) : masterPrefix g d=serial (LocalMasterSelector.prefixCode g d) := by
  unfold masterPrefix masterRoster LocalMasterSelector.prefixCode baseCut
  rw [←specialTaggedExact]
  congr 1
  rw [List.map_append,List.map_map,List.map_map]
  congr 1
  all_goals
    apply List.ext_getElem
    · simp
    · intros; simp

def paddedS (p q : Nat) : Nat :=
  let y := pv 0
  let x := pv 1
  chooseS (oneS q y) (chooseS (oneS q x) (ltS y x (oneS (serial PR.succ) z) z)
    (oneS (serial PR.succ) z)) (chooseS (oneS q x) z p)
theorem paddedSExact (p : PR 2) (q : PR 1) : paddedS (serial p) (serial q)=serial (paddedCut p q) := by
  unfold paddedS paddedCut
  simp only [pv0,pv1,z2,oneSExact,ltSExact,chooseSExact,inc]
theorem paddedSPR : Primrec₂ paddedS := by
  let qy : Nat × Nat→Nat := fun a=>oneS a.2 (pv 0)
  let qx : Nat × Nat→Nat := fun a=>oneS a.2 (pv 1)
  have hy : Primrec qy := oneSPR.comp Primrec.snd (Primrec.const _)
  have hx : Primrec qx := oneSPR.comp Primrec.snd (Primrec.const _)
  exact chooseSPR.comp (Primrec.pair hy (Primrec.pair
    (chooseSPR.comp (Primrec.pair hx (Primrec.const (ltS (pv 0) (pv 1) (oneS (serial PR.succ) z) z,oneS (serial PR.succ) z))))
    (chooseSPR.comp (Primrec.pair hx (Primrec.pair (Primrec.const z) Primrec.fst)))))

def fixedSelect (g a : Nat) : Nat :=
  chooseS (serial first) z
    (eqS (twoS (fixedPrefix g ((decode a).1-1)) (pv 0) (conS a)) (conS 1) (conS 1) z)
theorem fixedSelectPR : Primrec₂ fixedSelect :=
  chooseSPR.comp (Primrec.pair (Primrec.const (serial first)) (Primrec.pair (Primrec.const z)
    (eqSPR.comp (Primrec.pair (twoSPR.comp (Primrec.pair
      (fixedPrefixPR.comp Primrec.fst (Primrec.nat_sub.comp (firstPrim.comp Primrec.snd) (Primrec.const 1)))
      (Primrec.pair (Primrec.const (pv 0)) (conSPR.comp Primrec.snd)))) (Primrec.const (conS 1,conS 1,z))))))
theorem fixedSelectExact (g a : Nat) : fixedSelect g a=serial (GradeRankSelector.cutSelect g a) := by
  unfold fixedSelect GradeRankSelector.cutSelect
  rw [fixedPrefixExact]
  have pp : pv 0=serial (.proj 0 : PR 1) := by unfold pv serial; rfl
  unfold conS z
  rw [pp,twoSExact,eqSExact,chooseSExact]

def backS (g : Nat) := serial (LocalMasterSelector.backCode g)
theorem backSPR : Primrec backS := by
  change SyntaxPR LocalMasterSelector.backCode
  unfold LocalMasterSelector.backCode
  exact SyntaxPR.ltIf (SyntaxPR.const _) (SyntaxPR.numericalConstant Primrec.succ)
    (SyntaxPR.pair (SyntaxPR.const _) (SyntaxPR.const _))
    (SyntaxPR.pair (SyntaxPR.numericalConstant Primrec.id)
      (SyntaxPR.inc (SyntaxPR.pair (SyntaxPR.sub (SyntaxPR.const _) (SyntaxPR.numericalConstant Primrec.succ)) (SyntaxPR.const _))))

def masterSelect (a : Nat) : Nat :=
  chooseS (serial first) z
    (chooseS (oneS (serial LocalMasterSelector.goodCode) (backS (gradeOf a))) z
      (twoS (serial Graded.Wide.literal) (backS (gradeOf a)) (conS a)))
theorem masterSelectPR : Primrec masterSelect :=
  chooseSPR.comp (Primrec.pair (Primrec.const _) (Primrec.pair (Primrec.const _)
    (chooseSPR.comp (Primrec.pair (oneSPR.comp (Primrec.const _) (backSPR.comp firstPrim))
      (Primrec.pair (Primrec.const _) (twoSPR.comp (Primrec.pair (Primrec.const _)
        (Primrec.pair (backSPR.comp firstPrim) conSPR))))))))
theorem masterSelectExact (a : Nat) : masterSelect a=serial (LocalMasterSelector.select a) := by
  unfold masterSelect LocalMasterSelector.select backS conS z
  rw [oneSExact,twoSExact,chooseSExact,chooseSExact]

def fixedCutCode (g a : Nat) :=
  paddedS (fixedPrefix g ((decode a).1-1)) (fixedSelect g a)
def masterCutCode (a : Nat) :=
  paddedS (masterPrefix (gradeOf a) (widthOf a)) (masterSelect a)
theorem fixedCutCodePR : Primrec₂ fixedCutCode :=
  paddedSPR.comp (fixedPrefixPR.comp Primrec.fst (Primrec.nat_sub.comp (firstPrim.comp Primrec.snd) (Primrec.const 1))) fixedSelectPR
theorem masterCutCodePR : Primrec masterCutCode :=
  paddedSPR.comp (masterPrefixPR.comp firstPrim
    (firstPrim.comp (Primrec.nat_sub.comp secondPrim (Primrec.const 1)))) masterSelectPR
theorem fixedCutCodeExact (g a : Nat) :
    fixedCutCode g a=serial (GradeRankSelector.nameCutCode g a) := by
  rw [fixedCutCode,fixedPrefixExact,fixedSelectExact,paddedSExact]
  rfl
theorem masterCutCodeExact (a : Nat) :
    masterCutCode a=serial (LocalMasterSelector.cutCode a) := by
  rw [masterCutCode,masterPrefixExact,masterSelectExact,paddedSExact]
  rfl

#print axioms fixedCutCodePR
#print axioms masterCutCodePR
#print axioms fixedCutCodeExact
#print axioms masterCutCodeExact
#print axioms fixedPrefixPR
#print axioms masterPrefixPR
#print axioms fixedPrefixExact
#print axioms masterPrefixExact
end NativeQuery.SerialCutSyntax
