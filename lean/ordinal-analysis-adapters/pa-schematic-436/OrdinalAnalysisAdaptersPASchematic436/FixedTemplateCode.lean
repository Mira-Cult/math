import OrdinalAnalysisAdaptersPASchematic436.SchemaAlphaGraph
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
namespace PALogic.Schematic.Numeric
open Aperture.PRA Aperture.PRA.Packed Aperture.Bridge Aperture.Code
open PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.Certificate.NumericalCheck.Model
open L2Logic.L2 L2Logic.ACA0.Context PALogic.PAControls
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Aperture.PRA.Model M] {k:Nat}

/-- Compile a fixed finite source term with arbitrary numerical
canonical-term expressions as its variable environment. -/
def templateTerm (E:Nat→PR k):NTerm→PR k
  | .var x=>E x
  | .zero=>mkZero
  | .succ t=>mkSucc (templateTerm E t)
  | .add t u=>mkAdd (templateTerm E t) (templateTerm E u)
  | .mul t u=>mkMul (templateTerm E t) (templateTerm E u)

theorem templateTermValid (E:Nat→PR k)(v:Fin k→M)
    (h:∀ i,VTerm (eval (E i) v))(t:NTerm):
    VTerm (eval (templateTerm E t) v) := by
  induction t with
  | var=>apply h
  | zero=>exact validZero _
  | succ _ ih=>exact validSucc _ _ ih
  | add _ _ ih jh=>exact validAdd _ _ _ ih jh
  | mul _ _ ih jh=>exact validMul _ _ _ ih jh

theorem templateTermRaw (E:Nat→PR k)(v:Fin k→M)(t:NTerm):
    G (eval (templateTerm E t) v)=termEnv (fun i=>G (eval (E i) v)) t := by
  induction t with
  | var=>rfl
  | zero=>rw [templateTerm,rawZero];rfl
  | succ t ih=>rw [templateTerm,rawSucc,ih];rfl
  | add t u ih jh=>rw [templateTerm,rawAdd,ih,jh];rfl
  | mul t u ih jh=>rw [templateTerm,rawMul,ih,jh];rfl

def templateSizeCode : PALogic.Spec.PA.Form→PR k
  | .eq _ _ | .lt _ _=>constant 1
  | .imp p q=>inc (add (templateSizeCode p) (templateSizeCode q))
  | .neg p | .all _ p=>inc (templateSizeCode p)

theorem templateSizeExact (a:M)(p:PALogic.Spec.PA.Form)(v:Fin k→M):
    eval (templateSizeCode p) v=schemaSize a (ofPA p) := by
  induction p with
  | eq=>rw [templateSizeCode,constE];rfl
  | lt=>rw [templateSizeCode,constE];rfl
  | imp p q ih jh=>rw [templateSizeCode,incE,addE,ih,jh];rfl
  | neg p ih=>rw [templateSizeCode,incE,ih];rfl
  | all x p ih=>rw [templateSizeCode,incE,ih];rfl

/-- The exact logical-size canonical template code, with supplied
model term expressions. The fixed template is compiled structurally
and numerically; no host search or runtime syntax elaboration. -/
def templateForm (o:PR k)(E:Nat→PR k):PALogic.Spec.PA.Form→PR k
  | .eq t u=>mkEq (templateTerm E t) (templateTerm E u)
  | .lt t u=>mkLt (templateTerm E t) (templateTerm E u)
  | .imp p q=>mkImp (templateForm o E p) (templateForm o E q)
  | .neg p=>mkNeg (templateForm o E p)
  | .all x p=>
    let y:=add o (inc (templateSizeCode p))
    mkAll y (templateForm o (fun i=>if i=x then mkVar y else E i) p)

theorem templateFormValid (o:PR k)(E:Nat→PR k)(v:Fin k→M)
    (h:∀ i,VTerm (eval (E i) v))(p:PALogic.Spec.PA.Form):
    VForm (eval (templateForm o E p) v) := by
  induction p generalizing E with
  | eq t u=>exact validEq _ _ _ (templateTermValid E v h t) (templateTermValid E v h u)
  | lt t u=>exact validLt _ _ _ (templateTermValid E v h t) (templateTermValid E v h u)
  | imp p q ih jh=>exact validImp _ _ _ (ih E h) (jh E h)
  | neg p ih=>exact validNeg _ _ (ih E h)
  | all x p ih=>
    unfold templateForm
    apply validAll
    apply ih
    intro i
    split
    · exact validVar _ _
    · exact h _

theorem templateFormRaw (a:M)(o:PR k)(E:Nat→PR k)(v:Fin k→M)(p:PALogic.Spec.PA.Form):
    G (eval (templateForm o E p) v)=schemaNormEnv a (eval o v) (ofPA p) (fun i=>G (eval (E i) v)) := by
  induction p generalizing E with
  | eq t u=>rw [templateForm,rawEq,templateTermRaw,templateTermRaw];rfl
  | lt t u=>rw [templateForm,rawLt,templateTermRaw,templateTermRaw];rfl
  | imp p q ih jh=>rw [templateForm,rawImp,ih,jh];rfl
  | neg p ih=>rw [templateForm,rawNeg,ih];rfl
  | all x p ih=>
    unfold templateForm
    rw [rawAll,ih]
    let y:=add o (inc (templateSizeCode p))
    have ey:eval y v=eval o v ⊕ₚ S (schemaSize a (ofPA p)):=by unfold y;rw [addE,incE,templateSizeExact a]
    change pairN (lit 5) (pairN (eval y v) (schemaNormEnv a (eval o v) (ofPA p) (fun i=>G (eval (if i=x then mkVar y else E i) v))))=_
    rw [ofPA,schemaNormEnv,←ey]
    congr 2
    apply congrArg (schemaNormEnv a (eval o v) (ofPA p))
    funext i
    unfold envSet
    by_cases h:i=x
    · rw [ite_eq_left h,ite_eq_left h,rawVar];rfl
    · rw [ite_eq_right h,ite_eq_right h]

/-- Fixed original representation graph, with its standard positional
variable arguments replaced by actual model canonical terms. -/
def graphTemplate {m:Nat}(p:PR m)(o:PR k)(ts:Fin m→PR k)(u:PR k):PR k :=
  templateForm o (fun i=>if h:i<m then ts ⟨i,h⟩ else if i=m then u else mkZero)
    (PALogic.PRRepresentation.compile p (fun i=>.var i.val) (.var m))

theorem graphTemplateValid {m:Nat}(p:PR m)(o:PR k)(ts:Fin m→PR k)(u:PR k)(v:Fin k→M)
    (ht:∀ i,VTerm (eval (ts i) v))(hu:VTerm (eval u v)):
    VForm (eval (graphTemplate p o ts u) v) := by
  unfold graphTemplate
  apply templateFormValid
  intro i
  split
  · exact ht _
  · split
    · exact hu
    · exact validZero _

theorem graphTemplateRaw {m:Nat}(p:PR m)(o:PR k)(ts:Fin m→PR k)(u:PR k)(v:Fin k→M)(a:M):
    G (eval (graphTemplate p o ts u) v)=
      schemaNormEnv a (eval o v) (graphPattern p) (graphArgVals (fun i=>G (eval (ts i) v)) (G (eval u v))) := by
  unfold graphTemplate
  rw [templateFormRaw a]
  apply congrArg (schemaNormEnv a (eval o v) (graphPattern p))
  funext i
  unfold graphArgVals
  split <;> rename_i h
  · rfl
  · split <;> rename_i h'
    · rfl
    · rw [rawZero]
#print axioms templateFormRaw
#print axioms graphTemplateRaw
end PALogic.Schematic.Numeric
