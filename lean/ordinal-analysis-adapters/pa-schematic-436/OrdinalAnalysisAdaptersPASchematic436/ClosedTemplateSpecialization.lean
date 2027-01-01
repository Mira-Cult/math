import OrdinalAnalysisAdaptersPASchematic436.FixedPAInitial
import OrdinalAnalysisAdaptersPASchematic436.TemplateWitnessSubstitution
import OrdinalAnalysisAdaptersPAModel436.MixedSpecialization
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false
namespace PALogic.Schematic.Numeric
open Aperture.PRA Aperture.PRA.Packed Aperture.Bridge Aperture.Code
open PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.Certificate.NumericalCheck.Model
open PALogic.Spec.PA.Certificate.NumericalCheck
open L2Logic.L2 L2Logic.ACA0.Context
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Aperture.PRA.Model M] {k:Nat}

def zeroTemplateEnv : Nat→PR k := fun _=>mkZero

/-- A finite fixed accepted PA proof can be moved to the exact canonical
template form. The numerical compiler consumes the supplied actual proof
constant; it does not search for one. -/
def normalizeFixedProof (p:PALogic.Spec.PA.Form)(c:Nat)(o:PR k):PR k :=
  let f:=constant (encodeFormula p)
  mpProof f (logicalAlphaNormForm o f) (logicalAlphaNormForward o f) (constant c)

theorem normalizeFixedProofValid (p:PALogic.Spec.PA.Form)(c:Nat)(o:PR k)(v:Fin k→M)
    (h:test checkedPR c (encodeFormula p)=1)
    (closed:(ofPA p).freeNumVars=[])
    (ho:lit (formCode p)<ₚ eval o v):
    VProof (eval (normalizeFixedProof p c o) v) (eval (templateForm o zeroTemplateEnv p) v) := by
  let f:PR k:=constant (encodeFormula p)
  have hf:=fixedForm p v
  have hraw:G (eval f v)=lit (formCode p):=by unfold f;rw [constE,rawLitFormula]
  have hn:=logicalAlphaNormValid o f v hf
  have hfr:G (eval f v)<ₚ eval o v:=hraw.symm ▸ ho
  have eq:eval (logicalAlphaNormForm o f) v=eval (templateForm o zeroTemplateEnv p) v := by
    apply canonicalFormulaEq hn (templateFormValid _ _ _ (fun _=>validZero _) p)
    rw [logicalAlphaNormRead,sndPair,hraw,fixedAlphaInitial (Z:M) _ _ ho,templateFormRaw Z]
    apply schemaNormCongr
    intro i hi
    rw [closed] at hi
    contradiction
  have hp:=mpProofValid _ _ _ _ v (logicalAlphaNormProofs o f v hf hfr).1 (fixedProof c p h v) hn
  rw [eq] at hp
  exact hp

def closeTemplate (xs:List Nat)(p:PALogic.Spec.PA.Form):PALogic.Spec.PA.Form := xs.foldr PALogic.Spec.PA.Form.all p
def updateTemplateEnv (E:Nat→PR k)(x:Nat)(t:PR k):Nat→PR k :=
  fun i=>if i=x then t else E i
def numeralTemplateEnv (args:List (Nat×PR k))(E:Nat→PR k):Nat→PR k :=
  args.foldl (fun E a=>updateTemplateEnv E a.1 (numeralAt a.2)) E

def ClosedTemplateEnv (E:Nat→PR k)(v:Fin k→M):Prop :=
  ∀ i,VTerm (eval (E i) v) ∧ ∀ x:M,at2 varPR (G (eval (E i) v)) x=Z

theorem zeroTemplateEnvClosed (v:Fin k→M):ClosedTemplateEnv zeroTemplateEnv v := by
  intro i;refine ⟨validZero _,fun x=>?_⟩
  unfold zeroTemplateEnv
  rw [rawZero]
  exact varZero x

theorem numeralTemplateUpdateClosed (E:Nat→PR k)(x:Nat)(n:PR k)(v:Fin k→M)
    (h:ClosedTemplateEnv E v):ClosedTemplateEnv (updateTemplateEnv E x (numeralAt n)) v := by
  intro i
  unfold updateTemplateEnv
  split
  · refine ⟨numeralAtValid _ _,fun y=>?_⟩
    rw [numeralAtRaw,numeralNoVar]
  · exact h _

/-- Simultaneous assignment of the finite fixed theorem's variable
parameters, by actual universal instantiation at the generated high
binder names. Input values may be nonstandard model numerals. -/
def templateNumeralSpecialize (o:PR k)(E:Nat→PR k)(p:PALogic.Spec.PA.Form)(c:PR k):
    List (Nat×PR k)→PR k
  | []=>c
  | (x,n)::more=>
    let body:=closeTemplate (more.map Prod.fst) p
    let y:=add o (inc (templateSizeCode body))
    let q:=templateForm o (updateTemplateEnv E x (mkVar y)) body
    templateNumeralSpecialize o (updateTemplateEnv E x (numeralAt n)) p (instTermProof y q c (numeralAt n)) more

theorem templateNumeralSpecializeValid (o:PR k)(E:Nat→PR k)(p:PALogic.Spec.PA.Form)(c:PR k)
    (args:List (Nat×PR k))(v:Fin k→M)
    (hE:ClosedTemplateEnv E v)
    (hc:VProof (eval c v) (eval (templateForm o E (closeTemplate (args.map Prod.fst) p)) v)):
    VProof (eval (templateNumeralSpecialize o E p c args) v)
      (eval (templateForm o (numeralTemplateEnv args E) p) v) := by
  induction args generalizing E c with
  | nil=>exact hc
  | cons arg more ih=>
    rcases arg with ⟨x,n⟩
    let body:=closeTemplate (more.map Prod.fst) p
    let y:=add o (inc (templateSizeCode body))
    let Evar:=updateTemplateEnv E x (mkVar y)
    let Enew:=updateTemplateEnv E x (numeralAt n)
    let q:=templateForm o Evar body
    have hev:∀ i,VTerm (eval (Evar i) v):=by
      intro i;unfold Evar updateTemplateEnv;split
      · exact validVar _ _
      · exact (hE _).1
    have hq:=templateFormValid o Evar v hev body
    have hy:eval o v ⊕ₚ schemaSize (Z:M) (ofPA body)<ₚ eval y v:=by
      unfold y
      rw [addE,incE,templateSizeExact (Z:M),addS]
      exact leR _
    have hsub:=templateSubHigh (Z:M) o y (numeralAt n) Evar body v hev (numeralAtValid _ _) hy
    have ee:eval (mkSubst q y (numeralAt n)) v=eval (templateForm o Enew body) v:=by
      unfold q
      rw [hsub]
      apply canonicalFormulaEq (templateFormValid _ _ _ (fun i=>substTermCodeValid _ _ _ v (numeralAtValid _ _) (hev i)) body)
        (templateFormValid _ _ _ (fun i=>(numeralTemplateUpdateClosed E x n v hE i).1) body)
      rw [templateFormRaw (Z:M),templateFormRaw (Z:M)]
      apply congrArg (schemaNormEnv Z (eval o v) (ofPA body))
      funext i
      rw [substTermCodeRaw]
      unfold Evar updateTemplateEnv
      by_cases e:i=x
      · rw [ite_eq_left e,ite_eq_left e,rawVar]
        change at2 termSubPR (pairN Z (eval y v)) _=_
        rw [subVar,ite_eq_left rfl]
      · rw [ite_eq_right e,ite_eq_right e,termSubAbsent _ _ _ ((vTermIff _).mp (hE i).1).2 ((hE i).2 _)]
    have safe:at2 safePR (G (eval q v)) (pairN (eval y v) (G (eval (numeralAt n) v)))≠Z:=by
      rw [numeralAtRaw,safeNumeral _ _ _ ((vFormIff _).mp hq).2]
      exact Equations.nz _
    have hall:VProof (eval c v) (eval (mkAll y q) v):=hc
    have hi:=instTermValid y q c (numeralAt n) v hq (numeralAtValid _ _) hall safe
    unfold instTermForm at hi
    rw [ee] at hi
    exact ih Enew (instTermProof y q c (numeralAt n)) (numeralTemplateUpdateClosed E x n v hE) hi
#print axioms normalizeFixedProofValid
#print axioms templateNumeralSpecializeValid
end PALogic.Schematic.Numeric
