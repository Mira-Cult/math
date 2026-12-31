import ArithmeticCodingMathlib.SerializedComparator
import FiniteOrderAnalysis.HenkinOrderClosure

namespace NativeQuery.SerialCutSyntax
open Aperture.ComputabilityBridge.SerializedComparator

theorem foldr_natural {X Y K : Type} (ser : X→Y) (base : X) (b : Y)
    (source : K→X→X→X) (target : K→Y→Y→Y)
    (hb : b=ser base) (hs : ∀ k x r, target k (ser x) (ser r)=ser (source k x r))
    (ps : List (K × X)) :
    ((ps.map fun a=>(a.1,ser a.2)).foldr (fun a r=>target a.1 a.2 r) b)=
      ser (ps.foldr (fun a r=>source a.1 a.2 r) base) := by
  induction ps with
  | nil => exact hb
  | cons a ps ih =>
    simp only [List.map_cons,List.foldr_cons]
    exact (congrArg (target a.1 (ser a.2)) ih).trans (hs a.1 a.2 _)

open Aperture Aperture.Bridge Aperture.Batch Aperture.KB Aperture.Code
open Aperture.Graded.PrimitiveDescent.Index
open FiniteOrderAnalysis.HenkinOrderClosure
open Aperture.ComputabilityBridge
attribute [local irreducible] Aperture.Batch.encode serial pv oneS twoS eqS ltS conS

def imageG (item p : Nat) := twoS p (oneS item (pv 0)) (oneS item (pv 1))
theorem imageGExact (item : PR 1) (p : PR 2) : imageG (serial item) (serial p)=serial (imageRel p item) :=
  (congrArg₂ (twoS (serial p))
    ((congrArg (oneS (serial item)) pv0).trans (oneSExact item (.proj 0 : PR 2)))
    ((congrArg (oneS (serial item)) pv1).trans (oneSExact item (.proj 1 : PR 2)))).trans
      (twoSExact p (one item (.proj 0)) (one item (.proj 1)))

def stepSource (key item : PR 1) (j : Nat) (p r : PR 2) :=
  eqIf (one key (.proj 1)) (constant j) (imageRel p item) r
def stepTarget (key item : Nat) (j p r : Nat) :=
  eqS (oneS key (pv 1)) (conS j) (imageG item p) r

theorem stepExact (key item : PR 1) (j : Nat) (p r : PR 2) :
    stepTarget (serial key) (serial item) j (serial p) (serial r)=serial (stepSource key item j p r) := by
  have a : oneS (serial key) (pv 1)=serial (one key (.proj 1 : PR 2)) :=
    (congrArg (oneS (serial key)) pv1).trans (oneSExact key (.proj 1 : PR 2))
  have b : conS j=serial (constant (n:=2) j) := by unfold conS; exact (constantSerial (n:=2) j).symm
  have c := imageGExact item p
  unfold stepTarget stepSource
  have h := congrFun (congrFun (congrArg₂ eqS a b) (imageG (serial item) (serial p))) (serial r)
  exact h.trans ((congrArg (fun x=>eqS (serial (one key (.proj 1 : PR 2))) (serial (constant (n:=2) j)) x (serial r)) c).trans
      (eqSExact (one key (.proj 1 : PR 2)) (constant j) (imageRel p item) r))

theorem dispatchIsFold (key item : PR 1) (base : PR 2) (ps : List (Nat × PR 2)) :
    FiniteOrderAnalysis.HenkinOrderClosure.dispatch key item base ps=ps.foldr (fun a r=>stepSource key item a.1 a.2 r) (imageRel base item) := by
  induction ps with
  | nil => rfl
  | cons a ps ih =>
    rw [FiniteOrderAnalysis.HenkinOrderClosure.dispatch,List.foldr_cons,←ih]
    rfl

def dispatchG (key item base : Nat) (ps : List (Nat × Nat)) : Nat :=
  ps.foldr (fun a r=>stepTarget key item a.1 a.2 r) (imageG item base)

theorem dispatchGExact (key item : PR 1) (base : PR 2) (ps : List (Nat × PR 2)) :
    dispatchG (serial key) (serial item) (serial base) (ps.map fun a=>(a.1,serial a.2))=serial (FiniteOrderAnalysis.HenkinOrderClosure.dispatch key item base ps) := by
  rw [dispatchIsFold]
  exact foldr_natural (serial (n:=2)) (imageRel base item) (imageG (serial item) (serial base))
    (stepSource key item) (stepTarget (serial key) (serial item)) (imageGExact item base) (stepExact key item) ps

def taggedG (key item base : Nat) (ps : List (Nat × Nat)) : Nat :=
  ltS (oneS key (pv 0)) (oneS key (pv 1)) (oneS (serial PR.succ) z)
    (eqS (oneS key (pv 0)) (oneS key (pv 1)) (dispatchG key item base ps) z)

theorem taggedGExact (key item : PR 1) (base : PR 2) (ps : List (Nat × PR 2)) :
    taggedG (serial key) (serial item) (serial base) (ps.map fun a=>(a.1,serial a.2))=
      serial (taggedSum key item base ps) := by
  let u : PR 2 := one key (.proj 0)
  let v : PR 2 := one key (.proj 1)
  let f : PR 2 := FiniteOrderAnalysis.HenkinOrderClosure.dispatch key item base ps
  have eu : oneS (serial key) (pv 0)=serial u :=
    (congrArg (oneS (serial key)) pv0).trans (oneSExact key (.proj 0 : PR 2))
  have ev : oneS (serial key) (pv 1)=serial v :=
    (congrArg (oneS (serial key)) pv1).trans (oneSExact key (.proj 1 : PR 2))
  have ez : oneS (serial PR.succ) z=serial (inc (.zero : PR 2)) :=
    (congrArg (oneS (serial PR.succ)) z2).trans (oneSExact PR.succ (.zero : PR 2))
  have ef := dispatchGExact key item base ps
  have e1 := congrFun (congrFun (congrArg₂ eqS eu ev) (dispatchG (serial key) (serial item) (serial base)
    (ps.map fun a=>(a.1,serial a.2)))) z
  have e2 := congrArg₂ (eqS (serial u) (serial v)) ef z2
  have e := e1.trans (e2.trans (eqSExact u v f (.zero : PR 2)))
  unfold taggedG taggedSum
  exact (congrFun (congrFun (congrArg₂ ltS eu ev) (oneS (serial PR.succ) z)) _).trans
    ((congrArg₂ (ltS (serial u) (serial v)) ez e).trans (ltSExact u v (inc .zero) (eqIf u v f .zero)))

#print axioms dispatchGExact
#print axioms taggedGExact
end NativeQuery.SerialCutSyntax
