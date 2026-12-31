import OrdinalAnalysisAdaptersAggregateRealizerMathlib436.WitnessTypeCode
import OrderTypeDenotation
set_option autoImplicit false
namespace NativeLongAsk.OrderSemantic
open NativeLongAsk Denumerable Encodable
open NativeLongAsk.TypeDenotation

/-- Higher-kind semantic carrier with explicit evidence index at
proper types. An implementation separately includes the original
actual dictionary and its verified numerical witness producer. -/
structure WitnessSpecies where
  sourceOK : Value  →  Prop
  targetOK : Value  →  Prop
  rel : Value  →  Value  →  Nat  →  Prop

theorem WitnessSpecies.ext {A B : WitnessSpecies}
    (h₁ : A.sourceOK=B.sourceOK) (h₂ : A.targetOK=B.targetOK) (h₃ : A.rel=B.rel) : A=B := by
  cases A;cases B;simp_all

def WitnessDatum.species (A : WitnessDatum) : WitnessSpecies :=
  ⟨A.sourceOK,A.targetOK,A.rel⟩

def WitnessSpecies.Implements (S : WitnessSpecies) (d : Value) (w : Nat) : Prop :=
  ∃ A : WitnessDatum,A.species=S ∧ A.dict=d ∧ WitnessStable A ∧ witnessDictionaryCode A=w

def WitnessSpecies.arrow (A B : WitnessSpecies) : WitnessSpecies where
  sourceOK f := ∀ x,A.sourceOK x  →  ∃ y,Apply f x y ∧ B.sourceOK y
  targetOK f := ∀ x,A.targetOK x  →  ∃ y,Apply f x y ∧ B.targetOK y
  rel f p w := (∀ x,A.sourceOK x  →  ∃ y,Apply f x y ∧ B.sourceOK y) ∧
    (∀ x,A.targetOK x  →  ∃ y,Apply p x y ∧ B.targetOK y) ∧
    ∀ x y u,A.rel x y u  →  ∃ a b z,Apply f x a ∧ Apply p y b ∧ z∈evalIndex w u ∧ B.rel a b z

theorem effectiveActualArrowSpecies (A B : WitnessDatum) (s : WitnessStable B) (a b : Ty) (e : List Value)
    (hd : Eval (OrderPotential.joinTerm b) e B.dict) :
    (effectiveActualArrow A B s a b e hd).species=A.species.arrow B.species := rfl

abbrev WSpeciesAt := KindCarrier WitnessSpecies

def WitnessRealizes : (k : Kind)  →  WSpeciesAt k  →  Value  →  Nat  →  Prop
  | .star,S,d,w => S.Implements d w
  | .arr k l,F,d,w =>
    ∀ X z u,WitnessRealizes k X z u  → 
      ∃ p q r,Specialize d p ∧ Apply p z q ∧ r∈evalIndex w u ∧ WitnessRealizes l (F X) q r

abbrev WitnessAdmitted (k : Kind) :=
  {x : WSpeciesAt k × Value × Nat // WitnessRealizes k x.1 x.2.1 x.2.2}

def WitnessSpecies.universal (k : Kind) (F : WSpeciesAt k  →  WitnessSpecies) : WitnessSpecies where
  sourceOK f := ∀ x : WitnessAdmitted k,∃ a,Specialize f a ∧ (F x.val.1).sourceOK a
  targetOK p := ∀ x : WitnessAdmitted k,∃ a b,Specialize p a ∧ Apply a x.val.2.1 b ∧ (F x.val.1).targetOK b
  rel f p w :=
    (∀ x : WitnessAdmitted k,∃ a,Specialize f a ∧ (F x.val.1).sourceOK a) ∧
    (∀ x : WitnessAdmitted k,∃ a b,Specialize p a ∧ Apply a x.val.2.1 b ∧ (F x.val.1).targetOK b) ∧
    ∀ x : WitnessAdmitted k,∃ a b c z,Specialize f a ∧ Specialize p b ∧ Apply b x.val.2.1 c ∧
      z∈evalIndex w x.val.2.2 ∧ (F x.val.1).rel a c z

noncomputable def effectiveTypeAlgebra : TypeAlgebra :=
  ⟨WitnessSpecies,effectiveGround.species,WitnessSpecies.arrow,WitnessSpecies.universal⟩

abbrev WitnessTypeEnv := List (Any effectiveTypeAlgebra)
abbrev WDenote := TypeDenotation.Denote effectiveTypeAlgebra

theorem effectiveActualUniversalSpecies (k : Kind) (F : WSpeciesAt k  →  WitnessSpecies)
    (b : Ty) (e : List Value) (P : WitnessAdmitted k → WitnessDatum)
    (hP : ∀ x,(P x).species=F x.val.1)
    (s : ∀ x : WitnessAdmitted k,True → WitnessStable (P x)) (J : Nat)
    (hd : ActualWitnessProducer (fun _ : WitnessAdmitted k=>True) (fun x=>x.val.2.1) P b e)
    (hJ : DictionaryWitnessProducer (fun _ : WitnessAdmitted k=>True) (fun x=>x.val.2.2) P J) :
    (effectiveActualUniversal (fun _ : WitnessAdmitted k=>True) (fun x=>x.val.2.1)
      (fun x=>x.val.2.2) P s k b e J hd hJ).species=WitnessSpecies.universal k F := by
  have hs : ∀ x,(P x).sourceOK=(F x.val.1).sourceOK := fun x=>congrArg WitnessSpecies.sourceOK (hP x)
  have ht : ∀ x,(P x).targetOK=(F x.val.1).targetOK := fun x=>congrArg WitnessSpecies.targetOK (hP x)
  have hr : ∀ x,(P x).rel=(F x.val.1).rel := fun x=>congrArg WitnessSpecies.rel (hP x)
  apply WitnessSpecies.ext
  · funext f
    change witnessedUniversalSource (fun _ : WitnessAdmitted k=>True) P f=_
    simp [witnessedUniversalSource,WitnessSpecies.universal,hs]
  · funext f
    change witnessedUniversalTarget (fun _ : WitnessAdmitted k=>True) (fun x=>x.val.2.1) P f=_
    simp [witnessedUniversalTarget,WitnessSpecies.universal,ht]
  · funext f p w
    change witnessedUniversalRel (fun _ : WitnessAdmitted k=>True) (fun x=>x.val.2.1) (fun x=>x.val.2.2) P f p w=_
    simp [witnessedUniversalRel,witnessedUniversalSource,witnessedUniversalTarget,WitnessSpecies.universal,hs,ht,hr]

/-- Aligned actual dictionary values and actual numerical dictionary
witnesses for the entire type environment. -/
inductive WitnessRealizingEnv : WitnessTypeEnv → List Value → List Nat → Prop where
  | nil {d : List Value} {w : List Nat} : WitnessRealizingEnv [] d w
  | cons {e : WitnessTypeEnv} {d : List Value} {w : List Nat} {k : Kind} {S : WSpeciesAt k}
      {v : Value} {u : Nat} : WitnessRealizes k S v u  →  WitnessRealizingEnv e d w  → 
      WitnessRealizingEnv (⟨k,S⟩::e) (v::d) (u::w)

theorem WitnessRealizingEnv.lookup {e : WitnessTypeEnv} {d : List Value} {w : List Nat}
    (h : WitnessRealizingEnv e d w) {i : Nat} {S : Any effectiveTypeAlgebra} (hi : e[i]?=some S) :
    ∃ v u,d[i]?=some v ∧ w[i]?=some u ∧ WitnessRealizes S.1 S.2 v u := by
  induction h generalizing i with
  | nil=>simp at hi
  | @cons e d w k X v u hx h ih =>
    cases i with
    | zero=>simp at hi;subst S;exact ⟨v,u,rfl,rfl,hx⟩
    | succ i=>exact ih hi

#print axioms effectiveActualUniversalSpecies
#print axioms WitnessRealizingEnv.lookup
end NativeLongAsk.OrderSemantic