import OrdinalAnalysis.Capability.Justification
import OrdinalAnalysis.Conventional
import OrdinalAnalysis.ReflectionGrowth

/-! # Changing the weak base of an ordinal analysis

Search terms · proof transport | weak base extension | object well-foundedness |
syntactic translation | closed sequent checker | relative well-ordering

A calculus can take judgments more general than its formulas. Restrict its
*actual* checker to closed judgments. Transport checks with a proof translator
and formula meanings with a separate semantic equivalence. The latter need
hold only on the nominated formulas. No soundness or completeness assumption
on the target converts host truth into a proof.
-/
set_option autoImplicit false

namespace OrdinalAnalysis
open Capability.Derivation Capability.Justification
universe u v

/-- In particular the selected judgment can include an empty context. -/
def Calculus.closedBase (C : Calculus) (e : CheckerExact C)
    (imp : C.Formula → C.Formula → C.Formula) : NamedBase where
  name := C.name
  presentation := {
    Formula := C.Formula
    Proof := C.Proof
    checks := fun p f => C.checks p (C.closed f)
    proves := fun p f => C.accepts p (C.closed f)
    checkExact := fun p f => ⟨e.sound p (C.closed f), e.complete p (C.closed f)⟩ }
  implies := imp

theorem Calculus.closedBaseSound {C : Calculus} (e : CheckerExact C)
    (imp : C.Formula → C.Formula → C.Formula)
    {S : CalculusSemantics C} {m : S.Model}
    (sound : FixedModelSoundness C S m)
    (meaning : ∀ f, S.formula m f ↔ S.judgment m (C.closed f))
    (logic : ∀ p q, S.formula m (imp p q) ↔ (S.formula m p → S.formula m q)) :
    BaseSoundness (C.closedBase e imp) (S.formula m) where
  sound := fun p f h => (meaning f).mpr (sound p _ (e.sound p _ h))
  implication := logic

namespace WeakBaseTransfer
variable {A B : NamedBase} {map : A.presentation.Formula → B.presentation.Formula}
  (R : SyntacticProofTranslation (Calculus.ofNamedBase A) (Calculus.ofNamedBase B) map)
  {s : A.presentation.Formula → Prop} {t : B.presentation.Formula → Prop}
  {p q : A.presentation.Formula}

/-- Reuse a translation on general judgments, retaining its proof data.
The images of closed judgments must be literally right. -/
def closed {C D : Calculus} (e : CheckerExact C) (d : CheckerExact D)
    (i : C.Formula → C.Formula → C.Formula) (j : D.Formula → D.Formula → D.Formula)
    {f : C.Formula → D.Formula} {g : C.Judgment → D.Judgment}
    (h : ClosedTranslation C D f g) (r : SyntacticProofTranslation C D g) :
    SyntacticProofTranslation (Calculus.ofNamedBase (C.closedBase e i))
      (Calculus.ofNamedBase (D.closedBase d j)) f where
  transform a x := r.transform a (C.closed x)
  sound a x ha := by
    have hx := r.sound a (C.closed x) ha
    rw [h x] at hx
    exact hx

def proof (a : BaseProof A p) : BaseProof B (map p) :=
  ⟨R.transform a.proof p, (ofNamedBase_exact B).complete _ _
    (R.sound a.proof p ((ofNamedBase_exact A).sound _ _ a.accepted))⟩

/-- Semantic equivalence of the implication alone does not identify the
formula checked by the target. -/
def implication (comm : map (A.implies p q) = B.implies (map p) (map q))
    (a : BaseImplication A p q) : BaseImplication B (map p) (map q) :=
  Eq.mp (congrArg (BaseProof B) comm) (proof R a)

theorem meaning {P : Prop} (h : t (map p) ↔ s p) (a : FormulaMeaning s p P) :
    FormulaMeaning t (map p) P := ⟨h.trans a.exact⟩

def wf {Code : Type u} {O : Order Code}
    (h : t (map p) ↔ s p) (a : ObjectWF A O s p) :
    ObjectWF B O t (map p) :=
  ⟨meaning h a.meaning, proof R a.derivation⟩

def relative {Code : Type u} {O : Order Code} {P : Prop}
    (hp : t (map p) ↔ s p) (hq : t (map q) ↔ s q)
    (comm : map (A.implies p q) = B.implies (map p) (map q))
    (a : ObjectRelativeWF A O P s p q) :
    ObjectRelativeWF B O P t (map p) (map q) :=
  ⟨meaning hp a.premiseMeaning, meaning hq a.conclusionMeaning,
    implication R comm a.derivation⟩

def operator {I : Type u} {F : OrderFunctor.{v}} {input : I → RelationalOrder.{v}}
    {allowed : I → Prop} (h : t (map p) ↔ s p)
    (a : ObjectOperatorPreservation A F input allowed s p) :
    ObjectOperatorPreservation B F input allowed t (map p) :=
  ⟨meaning h a.meaning, proof R a.derivation⟩

def dilator {F : HigherOperator.{u}} {D : OrderFunctor.{u}}
    (hp : t (map p) ↔ s p) (hq : t (map q) ↔ s q)
    (comm : map (A.implies p q) = B.implies (map p) (map q))
    (a : ObjectDilatorPreservation A F D s p q) :
    ObjectDilatorPreservation B F D t (map p) (map q) :=
  ⟨meaning hp a.premiseMeaning, meaning hq a.conclusionMeaning,
    implication R comm a.derivation⟩

/-- The reflected theory, its fragment and its truth predicate stay fixed.
Only the base in which the equivalence is proved changes. -/
def reflection {F : Type u} {prov frag truth : F → Prop} {claim : Prop}
    (hp : t (map p) ↔ s p) (hq : t (map q) ↔ s q)
    (comm : ∀ x y, map (A.implies x y) = B.implies (map x) (map y))
    (a : ObjectReflectionCalibration A prov frag truth claim s p q) :
    ObjectReflectionCalibration B prov frag truth claim t (map p) (map q) :=
  ⟨meaning hp a.clockMeaning, meaning hq a.reflectionMeaning,
    implication R (comm p q) a.forward, implication R (comm q p) a.backward⟩

end WeakBaseTransfer
end OrdinalAnalysis
