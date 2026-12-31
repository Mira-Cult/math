import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.GeneralSeedModel
set_option autoImplicit false
set_option linter.unusedSimpArgs false
open scoped Classical
namespace ClassicalBuchholz.GeneralObject.Prepend
open Z3Source Z3Source.Diagram
open Aperture.Bridge Aperture.Formula Aperture.Names Aperture.Names.Mixed
open Aperture.Names.Mixed.Numerics
open FiniteOrderAnalysis.HenkinPRAModel
open FiniteOrderAnalysis.HenkinOrderClosure FiniteOrderAnalysis.HenkinNumericRecursion
open FiniteOrderAnalysis.HenkinOrderProduct FiniteOrderAnalysis.HenkinDefinableOrders
open ClassicalBuchholz.GeneralObject.Padding ClassicalBuchholz.GeneralObject.Seed
open scoped Aperture.PRA.Packed
noncomputable section
variable {B : Base}
local notation "fst" => Aperture.PRA.Packed.F
local notation "snd" => Aperture.PRA.Packed.G
local notation "literal" => Aperture.PRA.lit
local notation "oneM" => Aperture.PRA.at1
local notation "twoM" => Aperture.PRA.at2

theorem literal_ne_zero {n : Nat} (h : n≠0) : (literal n : Q B)≠0 := by
  cases n with
  | zero=>contradiction
  | succ n=>simp [Aperture.PRA.lit,succExact]

def swap (a : Q B) : Q B := oneM GeneralNumeric.prependSwap a
theorem swapExact (a : Q B) : swap a=if a=0 then S 0 else if a=S 0 then 0 else a := by
  unfold swap Aperture.PRA.at1 GeneralNumeric.prependSwap
  simp only [Aperture.PRA.chooseE,Aperture.PRA.Equations.proj,Aperture.PRA.push,Fin.cases_zero,Aperture.PRA.constE,
    show Aperture.Batch.encode 1 0=1 by decide,Aperture.PRA.lit,succExact,zeroExact]
  by_cases ha : a=0
  · rw [ha]
    have e : (0:Q B)=Aperture.PRA.Z := (zeroExact B).symm
    rw [e,Aperture.PRA.condZ,zeroExact]
    simp
  · have h : a≠Aperture.PRA.Z := by rwa [zeroExact]
    rw [Aperture.PRA.condNZ h,Aperture.PRA.Packed.eqIfE']
    simp only [Aperture.PRA.Equations.proj,Aperture.PRA.push,Fin.cases_zero,Aperture.PRA.constE,Aperture.PRA.Equations.zero,
      Aperture.PRA.lit,succExact,zeroExact,show Aperture.Batch.encode 1 0=1 by decide,ha,ite_false]

theorem swapInv (a : Q B) : swap (swap a)=a := by
  rw [swapExact a]
  by_cases ha : a=0
  · rw [ite_eq_left ha,swapExact]
    simp [ha,S_ne_zero]
  · rw [ite_eq_right ha]
    by_cases hb : a=S 0
    · rw [ite_eq_left hb,swapExact]
      simp [hb]
    · rw [ite_eq_right hb,swapExact,ite_eq_right ha,ite_eq_right hb]

theorem swappedTop : swap (0:Q B)=Aperture.PRA.Packed.pairN (S 0) 0 := by
  rw [swapExact,ite_eq_left rfl]
  -- pair(1,0)=1: the original Cantor pairing, in every PRA model.
  rw [←succExact,←zeroExact B]
  simp [Aperture.PRA.Packed.pairN,Aperture.PRA.addZ,Aperture.PRA.Packed.triS,Aperture.PRA.Packed.triZ]

def idx (a : Q B) : Q B := fst (swap a)
def part (a : Q B) : Q B := snd (swap a)

theorem topParts : idx (0:Q B)=S 0 ∧ part (0:Q B)=0 := by
  unfold idx part
  rw [swappedTop,Aperture.PRA.Packed.fstPair,Aperture.PRA.Packed.sndPair]
  exact ⟨rfl,rfl⟩

theorem partsInjective {a b : Q B} (hi : idx a=idx b) (hp : part a=part b) : a=b := by
  have e : swap a=swap b := by
    rw [←Aperture.PRA.Packed.decodePair (swap a),←Aperture.PRA.Packed.decodePair (swap b)]
    exact congrArg₂ Aperture.PRA.Packed.pairN hi hp
  exact (swapInv a).symm.trans ((congrArg swap e).trans (swapInv b))

theorem preValid (v : PR 1) (bottom : Nat) (a : Q B) :
    Valid (GeneralNumeric.prependTopValid v bottom) a ↔
      (idx a=0 ∧ part a<S (S 0)) ∨
      (idx a=S 0 ∧ part a≠literal bottom ∧ Valid v (part a)) := by
  change oneM (GeneralNumeric.prependTopValid v bottom) a=S 0 ↔ _
  unfold GeneralNumeric.prependTopValid
  unfold Aperture.PRA.at1
  rw [Aperture.PRA.oneE,Aperture.PRA.oneE]
  simp only [Aperture.PRA.Equations.proj,Aperture.PRA.push,Fin.cases_zero]
  change oneM (GeneralNumeric.prependValid v bottom) (swap a)=S 0 ↔ _
  unfold Aperture.PRA.at1 GeneralNumeric.prependValid
  rw [Aperture.PRA.chooseE]
  simp only [Aperture.PRA.oneE,Aperture.PRA.Packed.fE,Aperture.PRA.Equations.proj,Aperture.PRA.push,Fin.cases_zero]
  by_cases hi : idx a=0
  · have hi' : fst (swap a)=Aperture.PRA.Z := by rwa [zeroExact]
    rw [hi',Aperture.PRA.condZ,ltIfM]
    simp only [Aperture.PRA.oneE,Aperture.PRA.Packed.gE,Aperture.PRA.Equations.proj,Aperture.PRA.push,Fin.cases_zero,
      Aperture.PRA.incE,Aperture.PRA.Equations.zero,succExact,zeroExact]
    change (if part a<S (S 0) then S 0 else 0)=S 0 ↔ _
    by_cases h : part a<S (S 0) <;> simp [h,hi,Ne.symm (S_ne_zero (0:Q B))]
  · have hi' : fst (swap a)≠Aperture.PRA.Z := by rwa [zeroExact]
    rw [Aperture.PRA.condNZ hi',Aperture.PRA.Packed.eqIfE']
    simp only [Aperture.PRA.oneE,Aperture.PRA.Packed.fE,Aperture.PRA.Equations.proj,Aperture.PRA.push,Fin.cases_zero,
      Aperture.PRA.incE,Aperture.PRA.Equations.zero,succExact,zeroExact]
    change (if idx a=S 0 then _ else 0)=S 0 ↔ _
    by_cases h : idx a=S 0
    · rw [ite_eq_left h,Aperture.PRA.Packed.eqIfE']
      simp only [Aperture.PRA.oneE,Aperture.PRA.Packed.gE,Aperture.PRA.Equations.proj,Aperture.PRA.push,Fin.cases_zero,
        Aperture.PRA.constE,Aperture.PRA.Equations.zero,zeroExact]
      change (if part a=literal bottom then 0 else oneM v (part a))=S 0 ↔ _
      by_cases hp : part a=literal bottom <;> simp [hi,h,hp,Padding.Valid,Ne.symm (S_ne_zero (0:Q B))] ; rfl
    · rw [ite_eq_right h]
      simp [h,hi,Ne.symm (S_ne_zero (0:Q B))]

theorem preCmp (p : PR 2) (a b : Q B) :
    below (GeneralNumeric.prependTopRawCmp p) a b ↔
       idx a < idx b ∨ (idx a=idx b ∧
        if idx a=0 then part a<part b else below p (part a) (part b)) := by
  change twoM (GeneralNumeric.prependTopRawCmp p) a b=S 0 ↔ _
  unfold GeneralNumeric.prependTopRawCmp Aperture.PRA.at2
  rw [Aperture.PRA.twoE]
  simp only [Aperture.PRA.oneE,Aperture.PRA.Equations.proj,Aperture.PRA.push,Fin.cases_zero,Aperture.PRA.push,Fin.cases_zero,
    show (1:Fin 2)=Fin.succ 0 by rfl,Fin.cases_succ]
  change twoM (GeneralNumeric.prependRawCmp p) (swap a) (swap b)=S 0 ↔ _
  unfold Aperture.PRA.at2 GeneralNumeric.prependRawCmp
  rw [ltIfM]
  simp only [Aperture.PRA.oneE,Aperture.PRA.Packed.fE,Aperture.PRA.Equations.proj,Aperture.PRA.push,Fin.cases_zero,
    Aperture.PRA.push,Fin.cases_zero,show (1:Fin 2)=Fin.succ 0 by rfl,Fin.cases_succ,
    Aperture.PRA.incE,Aperture.PRA.Equations.zero,succExact,zeroExact]
  change (if idx a < idx b then S 0 else _)=S 0 ↔ _
  by_cases h : idx a < idx b
  · simp [h]
  · rw [ite_eq_right h,Aperture.PRA.Packed.eqIfE']
    simp only [Aperture.PRA.oneE,Aperture.PRA.Packed.fE,Aperture.PRA.Equations.proj,Aperture.PRA.push,Fin.cases_zero,Aperture.PRA.push,
      Fin.cases_zero,show (1:Fin 2)=Fin.succ 0 by rfl,Fin.cases_succ]
    change (if idx a=idx b then _ else _)=S 0 ↔ _
    by_cases he : idx a=idx b
    · rw [ite_eq_left he,Aperture.PRA.chooseE]
      simp only [Aperture.PRA.oneE,Aperture.PRA.Packed.fE,Aperture.PRA.Equations.proj,Aperture.PRA.push,Fin.cases_zero,Aperture.PRA.push,
        Fin.cases_zero,show (1:Fin 2)=Fin.succ 0 by rfl,Fin.cases_succ]
      by_cases hz : idx a=0
      · have hz' : fst (swap a)=Aperture.PRA.Z := by rwa [zeroExact]
        rw [hz',Aperture.PRA.condZ,ltIfM]
        simp only [Aperture.PRA.oneE,Aperture.PRA.Packed.gE,Aperture.PRA.Equations.proj,Aperture.PRA.push,Fin.cases_zero,
          Aperture.PRA.push,Fin.cases_zero,show (1:Fin 2)=Fin.succ 0 by rfl,Fin.cases_succ,
          Aperture.PRA.incE,Aperture.PRA.Equations.zero,succExact,zeroExact]
        change (if part a<part b then S 0 else 0)=_ ↔ _
        by_cases hh : part a<part b <;> simp [h,he,hz,hh,Numerics.irreflexive,show idx b=0 from he.symm.trans hz,Ne.symm (S_ne_zero (0:Q B))]
      · have hz' : fst (swap a)≠Aperture.PRA.Z := by rwa [zeroExact]
        rw [Aperture.PRA.condNZ hz',Aperture.PRA.twoE]
        simp only [Aperture.PRA.oneE,Aperture.PRA.Packed.gE,Aperture.PRA.Equations.proj,Aperture.PRA.push,Fin.cases_zero,
          Aperture.PRA.push,Fin.cases_zero,show (1:Fin 2)=Fin.succ 0 by rfl,Fin.cases_succ]
        change twoM p (part a) (part b)=S 0 ↔ _
        simp [h,he,hz,FiniteOrderAnalysis.HenkinOrderProduct.below,Numerics.irreflexive,show idx b≠0 from fun hh=>hz (he.trans hh)]; rfl
    · rw [ite_eq_right he,Aperture.PRA.Equations.zero,zeroExact]
      simp [h,he,Ne.symm (S_ne_zero (0:Q B))]

#print axioms preValid
#print axioms preCmp
end
end ClassicalBuchholz.GeneralObject.Prepend
