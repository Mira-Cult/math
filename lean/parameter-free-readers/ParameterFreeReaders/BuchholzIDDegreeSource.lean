import ParameterFreeReaders.BuchholzIDGrade

namespace ParameterFreeReaders.Buchholz.ID
open ParameterFreeReaders.Buchholz

theorem Exposure.complexNotArithmetic {e : Exposure} (h : e.complex=true) :
    e.cutFormula.isArithmetic=false := by
  cases e with
  | ax | rep | high => cases h
  | ordinary r p =>
    cases r with
    | cut C => cases C <;> first | rfl | (change false=true at h; cases h)
    | _ => cases h

theorem Proof.complexHeadChildren (B : Bank) (truth : Nat → List Nat → Bool)
    {h : Proof} {p : Nat → Option Proof}
    (he : h.head B truth=.ordinary p) (hc : (h.expose B truth).complex=true) :
    ∃ x y,p 0=some x ∧ p 1=some y := by
  have hh := Proof.exposeCutChildren B truth h
  cases hp : h.expose B truth with
  | ax | rep | high => rw [hp] at hc; cases hc
  | ordinary r p' =>
    rw [hp] at hc hh
    simp [Proof.head,hp,Exposure.head] at he
    subst p'
    cases r with
    | cut C => exact hh
    | _ => cases hc

def degreeSource (B : Bank) (truth : Nat → List Nat → Bool) (ν : Nat) :
    DegreeSource Proof (Proof.head B truth) ν where
  E := Proof.E
  cut := fun h=>Proof.R (h.expose B truth).cutFormula
  complex := fun h=>(h.expose B truth).complex
  valid := fun h=>h.grade≤ν
  headEq := fun h _=>Proof.degreeHeadEq B truth h
  repValid := by
    intro h q hv he
    have hg := (Proof.headGrade B truth h).mono hv
    rw [he] at hg
    exact hg
  ordValid := by
    intro h p n q hv he hp
    have hg := (Proof.headGrade B truth h).mono hv
    rw [he] at hg
    exact hg n q hp
  highBound := by
    intro h μ s E p hv he
    have hg := (Proof.headGrade B truth h).mono hv
    rw [he] at hg
    exact hg.1
  specialValid := by
    intro h μ s E p hv he
    have hg := (Proof.headGrade B truth h).mono hv
    rw [he] at hg
    exact hg.2.1
  genuineValid := by
    intro h μ s E p q hv he hq
    have hg := (Proof.headGrade B truth h).mono hv
    have hr := Proof.headReady B truth h
    rw [he] at hg hr
    exact hg.2.2 q ((hr q).mp hq)
  complexChildren := fun _ he hc => Proof.complexHeadChildren B truth he hc
  cutWitness := fun a b h _ x y _ _ hc _ _ wx wy =>
    reductionMajorizer (reductionSource B truth (h.expose B truth).cutFormula)
      a (.E x) wx b (.E y) (Exposure.complexNotArithmetic hc) wy

#print axioms degreeSource

end ParameterFreeReaders.Buchholz.ID
