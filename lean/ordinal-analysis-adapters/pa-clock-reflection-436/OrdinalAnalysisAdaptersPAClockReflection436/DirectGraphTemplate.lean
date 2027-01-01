import OrdinalAnalysisAdaptersPAClockReflection436.DirectGraphSyntax
import OrdinalAnalysisAdaptersPAClockReflection436.RelationTemplateCode

/-! Exact normalized numerical template for direct source graph atoms.
The graph compiler on each atom is literally the established graphTemplate,
with its explicit output term. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 10000000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
namespace L2Logic.DirectGraph
open Aperture.PRA Aperture.PRA.Packed Aperture.Code Aperture.Bridge
open PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.Certificate.NumericalCheck.Model
open PALogic.Schematic.Numeric
open L2Logic.L2 L2Logic.ACA0.Context PALogic.PRRepresentation
open L2Logic.PredicateMacro (Arg)
open scoped Aperture.PRA.Packed
attribute [local instance] Classical.propDecidable
variable {M:Type} [Ops M] [Model M] {k:Nat}

def argTemplate {n:Nat}(a:Arg n)(xs:Fin n→PR k):PR k :=
  match a with
  | .var i=>xs i
  | .zero=>mkZero
  | .succ a=>mkSucc (argTemplate a xs)

theorem argTemplateValid {n:Nat}(a:Arg n)(xs:Fin n→PR k)(v:Fin k→M)
    (h:∀ i,VTerm (eval (xs i) v)):VTerm (eval (argTemplate a xs) v) := by
  induction a with
  | var=>exact h _
  | zero=>exact validZero _
  | succ a ih=>exact validSucc _ _ ih

theorem argTemplateRaw {n:Nat}(a:Arg n)(xs:Fin n→PR k)(v:Fin k→M)
    (ts:Fin n→NTerm)(E:Nat→M)(h:∀ i,G (eval (xs i) v)=termEnv E (ts i)):
    G (eval (argTemplate a xs) v)=termEnv E (a.term ts) := by
  induction a with
  | var=>exact h _
  | zero=>rw [argTemplate,Arg.term,rawZero,termEnv]
  | succ a ih=>rw [argTemplate,Arg.term,rawSucc,termEnv,ih]

def sizeCode : {n:Nat}→GraphMacro n→PR k
  | _,@GraphMacro.graph _ m p _ _=>templateSizeCode (PALogic.PRRepresentation.compile p (fun i=>.var i.val) (.var m))
  | _,.imp p q=>inc (add (sizeCode p) (sizeCode q))
  | _,.neg p | _,.all p=>inc (sizeCode p)

def template (o:PR k): {n:Nat}→GraphMacro n→(Fin n→PR k)→PR k
  | _,.graph p args out,xs=>graphTemplate p o (fun i=>argTemplate (args i) xs) (argTemplate out xs)
  | _,.imp p q,xs=>mkImp (template o p xs) (template o q xs)
  | _,.neg p,xs=>mkNeg (template o p xs)
  | _,.all p,xs=>let y:=add o (inc (sizeCode p));mkAll y (template o p (Fin.cases (mkVar y) xs))

theorem sizeCodeExact {n:Nat}(r:GraphMacro n)(ts:Fin n→NTerm)(a:M)(v:Fin k→M):
    eval (sizeCode r) v=schemaSize a (compile r ts) := by
  induction r with
  | graph p args out=>rw [sizeCode,templateSizeExact (Z:M)];exact schemaGraphSize (Z:M) a p _ _ _ _
  | imp p q ih jh=>rw [sizeCode,incE,addE,compile,schemaSize,ih,jh]
  | neg p ih=>rw [sizeCode,incE,compile,schemaSize,ih]
  | all p ih=>rw [sizeCode,incE,compile,schemaSize,ih]

theorem templateValid {n:Nat}(r:GraphMacro n)(o:PR k)(xs:Fin n→PR k)(v:Fin k→M)
    (h:∀ i,VTerm (eval (xs i) v)):VForm (eval (template o r xs) v) := by
  induction r with
  | graph p args out=>exact graphTemplateValid _ _ _ _ _ (fun i=>argTemplateValid _ _ _ h) (argTemplateValid _ _ _ h)
  | imp p q ih jh=>exact validImp _ _ _ (ih _ h) (jh _ h)
  | neg p ih=>exact validNeg _ _ (ih _ h)
  | all p ih=>
    apply validAll
    apply ih
    intro i
    refine Fin.cases ?_ (fun j=>h j) i
    exact validVar _ _

theorem templateRaw {n:Nat}(r:GraphMacro n)(o:PR k)(xs:Fin n→PR k)(v:Fin k→M)
    (a:M)(ts:Fin n→NTerm)(E:Nat→M)(h:∀ i,G (eval (xs i) v)=termEnv E (ts i)):
    G (eval (template o r xs) v)=schemaNormEnv a (eval o v) (compile r ts) E := by
  induction r generalizing E with
  | graph p args out=>
    rw [template,graphTemplateRaw _ _ _ _ _ a,compile,schemaGraphPattern]
    apply congrArg (schemaNormEnv a (eval o v) (graphPattern p))
    congr 1
    · funext i;exact argTemplateRaw _ _ _ _ _ h
    · exact argTemplateRaw _ _ _ _ _ h
  | imp p q ih jh=>rw [template,rawImp,compile,schemaNormEnv,ih _ _ _ h,jh _ _ _ h]
  | neg p ih=>rw [template,rawNeg,compile,schemaNormEnv,ih _ _ _ h]
  | all p ih=>
    unfold template
    let y:=add o (inc (sizeCode p))
    let b:=bound ts .zero
    let ty:=eval y v
    have ey:ty=eval o v⊕ₚS (schemaSize a (compile p (Fin.cases (.var b) ts))):=by
      unfold ty y;rw [addE,incE,sizeCodeExact p _ a]
    rw [rawAll,compile,schemaNormEnv]
    change pairN (lit 5) (pairN ty _) = pairN (lit 5) (pairN (eval o v⊕ₚS _) _)
    rw [←ey]
    apply congrArg (fun u=>pairN (lit 5) (pairN ty u))
    apply ih _ _ _
    intro i
    refine Fin.cases ?_ (fun j=>?_) i
    · rw [Fin.cases_zero,Fin.cases_zero,rawVar,termEnv,envSet,ite_eq_left rfl];rfl
    · simp only [Fin.cases_succ]
      rw [h]
      apply termEnvCongr
      intro j' hj'
      rw [envSet,ite_eq_right (Nat.ne_of_lt (boundArg ts .zero j j' hj'))]

theorem eraseExact {n:Nat}(r:GraphMacro n)(ts:Fin n→NTerm):
    ofPA (L2Logic.PAOnly.erase (compile r ts))=compile r ts := by
  induction r with
  | graph p args out=>rw [compile,L2Logic.ACA0.Context.graph,L2Logic.PAOnly.eraseOfPA]
  | imp p q ih jh=>rw [compile,L2Logic.PAOnly.erase,ofPA,ih,jh]
  | neg p ih=>rw [compile,L2Logic.PAOnly.erase,ofPA,ih]
  | all p ih=>rw [compile,L2Logic.PAOnly.erase,ofPA,ih]

/-- Direct source law specialized at the actual canonical argument
programs. The formula parity is syntactic equality, not model validity. -/
theorem templateEq {n:Nat}(r:GraphMacro n)(ts:Fin n→NTerm)
    (o:PR k)(xs:Fin n→PR k)(E:Nat→PR k)(v:Fin k→M)
    (hx:∀ i,VTerm (eval (xs i) v))(he:∀ i,VTerm (eval (E i) v))
    (h:∀ i,G (eval (xs i) v)=G (eval (templateTerm E (ts i)) v)):
    eval (template o r xs) v=
      eval (templateForm o E (L2Logic.PAOnly.erase (compile r ts))) v := by
  apply canonicalFormulaEq (templateValid r o xs v hx) (templateFormValid _ _ _ he _)
  rw [templateFormRaw (Z:M),eraseExact]
  apply templateRaw r o xs v Z ts
  intro i
  rw [←templateTermRaw];exact h i

#print axioms templateEq
end L2Logic.DirectGraph
