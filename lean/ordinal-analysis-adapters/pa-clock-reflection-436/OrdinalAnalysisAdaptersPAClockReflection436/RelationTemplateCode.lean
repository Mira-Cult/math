import OrdinalAnalysisAdaptersPASchematic436.FixedTemplateCode
import OrdinalAnalysisAdaptersPAModel436.NumeralEqualityLogic
import L2Logic.RelationAlpha
import L2Logic.PAReplay.PAErasure

/-! Exact normalization of the existing relation compiler into a
primitive-recursive numerical template, with the arithmetic PR checks
kept literal. In particular this does not identify two semantically
equivalent PR programs merely because their values agree. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 10000000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
namespace PALogic.Schematic.Numeric
open Aperture.PRA Aperture.PRA.Packed Aperture.Code Aperture.Bridge
open PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.Certificate.NumericalCheck.Model
open L2Logic.Arithmetized L2Logic.Arithmetized.Relation
open L2Logic.L2 L2Logic.ACA0.Context PALogic.PRRepresentation
open scoped Aperture.PRA.Packed
attribute [local instance] Classical.propDecidable
variable {M:Type} [Ops M] [Model M] {k:Nat}

def NoMem : {n:Nat}→Relation n→Prop
  | _,.check _=>True
  | _,.mem ..=>False
  | _,.imp p q=>NoMem p∧NoMem q
  | _,.neg p | _,.all p=>NoMem p

def relationSize : {n:Nat}→Relation n→PR k
  | n,.check p=>templateSizeCode (PALogic.PRRepresentation.compile p (fun i=>.var i.val) (.var n))
  | _,.mem ..=>constant 1
  | _,.imp p q=>inc (add (relationSize p) (relationSize q))
  | _,.neg p | _,.all p=>inc (relationSize p)

def relationTemplate (o:PR k): {n:Nat}→Relation n→(Fin n→PR k)→PR k
  | _,.check p,xs=>graphTemplate p o xs (mkSucc mkZero)
  | _,.mem ..,_=>mkEq mkZero mkZero
  | _,.imp p q,xs=>mkImp (relationTemplate o p xs) (relationTemplate o q xs)
  | _,.neg p,xs=>mkNeg (relationTemplate o p xs)
  | _,.all p,xs=>
    let y:=add o (inc (relationSize p))
    mkAll y (relationTemplate o p (Fin.cases (mkVar y) xs))

theorem relationSizeExact {n:Nat}(p:Relation n)(hp:NoMem p)(ts:Fin n→NTerm)(a:M)(v:Fin k→M):
    eval (relationSize p) v=schemaSize a (p.compile ts) := by
  induction p with
  | check p=>
    rw [relationSize,templateSizeExact (Z:M)]
    exact schemaGraphSize Z a p _ ts _ (.num 1)
  | mem X p=>exact False.elim hp
  | imp p q ih jh=>rw [relationSize,incE,addE,Relation.compile,schemaSize,ih hp.1 ts,jh hp.2 ts]
  | neg p ih=>rw [relationSize,incE,Relation.compile,schemaSize,ih hp ts]
  | all p ih=>rw [relationSize,incE,Relation.compile,schemaSize,ih hp]

theorem relationTemplateValid {n:Nat}(r:Relation n)(o:PR k)(xs:Fin n→PR k)(v:Fin k→M)
    (h:∀ i,VTerm (eval (xs i) v)):VForm (eval (relationTemplate o r xs) v) := by
  induction r with
  | check p=>exact graphTemplateValid _ _ _ _ _ h (validSucc _ _ (validZero _))
  | mem X p=>exact validEq _ _ _ (validZero _) (validZero _)
  | imp p q ih jh=>exact validImp _ _ _ (ih _ h) (jh _ h)
  | neg p ih=>exact validNeg _ _ (ih _ h)
  | all p ih=>
    apply validAll
    apply ih
    intro i
    refine Fin.cases ?_ (fun j=>h j) i
    exact validVar _ _

/-- The exact canonical formula code computed from a fixed relation
equals the normalized compiler output under matching canonical terms. -/
theorem relationTemplateRaw {n:Nat}(r:Relation n)(hr:NoMem r)
    (o:PR k)(xs:Fin n→PR k)(v:Fin k→M)(a:M)(ts:Fin n→NTerm)(E:Nat→M)
    (h:∀ i,G (eval (xs i) v)=termEnv E (ts i)):
    G (eval (relationTemplate o r xs) v)=schemaNormEnv a (eval o v) (r.compile ts) E := by
  induction r generalizing E with
  | check p=>
    rw [relationTemplate,graphTemplateRaw _ _ _ _ _ a,Relation.compile]
    change _=schemaNormEnv a (eval o v) (graph p ts (.num 1)) E
    rw [schemaGraphPattern]
    apply congrArg (schemaNormEnv a (eval o v) (graphPattern p))
    congr 1
    · funext i;exact h i
    · rw [rawSucc,rawZero];rfl
  | mem X p=>exact False.elim hr
  | imp p q ih jh=>rw [relationTemplate,rawImp,Relation.compile,schemaNormEnv,ih hr.1 _ _ _ h,jh hr.2 _ _ _ h]
  | neg p ih=>rw [relationTemplate,rawNeg,Relation.compile,schemaNormEnv,ih hr _ _ _ h]
  | all p ih=>
    unfold relationTemplate
    let y:=add o (inc (relationSize p))
    let b:=bound ts .zero
    let ty:=eval y v
    have ey:ty=eval o v⊕ₚS (schemaSize a (p.compile (Fin.cases (.var b) ts))):=by
      unfold ty y
      rw [addE,incE,relationSizeExact p hr _ a]
    rw [rawAll,Relation.compile,schemaNormEnv]
    change pairN (lit 5) (pairN ty _) = pairN (lit 5) (pairN (eval o v⊕ₚS _) _)
    rw [←ey]
    apply congrArg (fun u=>pairN (lit 5) (pairN ty u))
    apply ih hr _ _ _
    intro i
    refine Fin.cases ?_ (fun j=>?_) i
    · rw [Fin.cases_zero,Fin.cases_zero,rawVar,termEnv,envSet,ite_eq_left rfl]
      rfl
    · simp only [Fin.cases_succ]
      rw [h]
      apply termEnvCongr
      intro j' hj'
      rw [envSet,ite_eq_right (Nat.ne_of_lt (boundArg ts .zero j j' hj'))]

theorem relationEraseExact {n:Nat}(r:Relation n)(hr:NoMem r)(ts:Fin n→NTerm):
    ofPA (L2Logic.PAOnly.erase (r.compile ts))=r.compile ts := by
  induction r with
  | check p=>rw [Relation.compile,L2Logic.PAOnly.eraseOfPA]
  | mem X p=>exact False.elim hr
  | imp p q ih jh=>rw [Relation.compile,L2Logic.PAOnly.erase,ofPA,ih hr.1,jh hr.2]
  | neg p ih=>rw [Relation.compile,L2Logic.PAOnly.erase,ofPA,ih hr]
  | all p ih=>rw [Relation.compile,L2Logic.PAOnly.erase,ofPA,ih hr]

/-- The specialized PA theorem template and the independently defined
relation template have the identical canonical numeric formula. -/
theorem relationTemplateEq {n:Nat}(r:Relation n)(hr:NoMem r)(ts:Fin n→NTerm)
    (o:PR k)(xs:Fin n→PR k)(E:Nat→PR k)(v:Fin k→M)
    (hx:∀ i,VTerm (eval (xs i) v))(he:∀ i,VTerm (eval (E i) v))
    (h:∀ i,G (eval (xs i) v)=G (eval (templateTerm E (ts i)) v)):
    eval (relationTemplate o r xs) v=
      eval (templateForm o E (L2Logic.PAOnly.erase (r.compile ts))) v := by
  apply canonicalFormulaEq (relationTemplateValid r o xs v hx) (templateFormValid _ _ _ he _)
  rw [templateFormRaw (Z:M),relationEraseExact r hr]
  apply relationTemplateRaw r hr o xs v Z ts
  intro i
  rw [←templateTermRaw]
  exact h i

#print axioms relationTemplateEq
#print axioms relationTemplateValid
#print axioms relationTemplateRaw
end PALogic.Schematic.Numeric
