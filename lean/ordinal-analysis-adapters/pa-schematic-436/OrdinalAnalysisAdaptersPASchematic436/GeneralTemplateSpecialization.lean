import OrdinalAnalysisAdaptersPASchematic436.ClosedTemplateSpecialization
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

attribute [local instance] Classical.propDecidable

def LowTerm (o t:PR k)(v:Fin k→M):Prop :=
  VTerm (eval t v) ∧ ∀ y:M, eval o v<ₚy → at2 varPR (G (eval t v)) y=Z

def LowTemplateEnv (o:PR k)(E:Nat→PR k)(v:Fin k→M):Prop := ∀ i,LowTerm o (E i) v

def termTemplateEnv (args:List (Nat×PR k))(E:Nat→PR k):Nat→PR k :=
  args.foldl (fun E a=>updateTemplateEnv E a.1 a.2) E

omit [Aperture.PRA.Model M] in theorem lowTemplateUpdate (o:PR k)(E:Nat→PR k)(x:Nat)(n:PR k)(v:Fin k→M)
    (h:LowTemplateEnv o E v)(hn:LowTerm o n v):
    LowTemplateEnv o (updateTemplateEnv E x n) v := by
  intro i
  unfold updateTemplateEnv
  split
  · exact hn
  · exact h _

theorem schemaNormSafe (a o x t:M)(p:PALogic.Spec.PA.Form)(E:Nat→M)
    (ht:∀ y:M,o<ₚy→at2 varPR t y=Z):
    at2 safePR (schemaNormEnv a o (ofPA p) E) (pairN x t)=S Z := by
  induction p generalizing E with
  | eq u v=>rw [ofPA,schemaNormEnv,safeAtom 0 _ _ _ (Or.inl rfl)]
  | lt u v=>rw [ofPA,schemaNormEnv,safeAtom 1 _ _ _ (Or.inr rfl)]
  | imp p q ih jh=>rw [ofPA,schemaNormEnv,safeImp,ih E,jh E,condS]
  | neg p ih=>rw [ofPA,schemaNormEnv,safeNeg,ih E]
  | all b p ih=>
    rw [ofPA,schemaNormEnv,safeAll]
    split
    · rfl
    · rw [ht _ (nameAbove _ _ (Equations.nz _)),condZ,condS,ih]

def templateTermSpecialize (o:PR k)(E:Nat→PR k)(p:PALogic.Spec.PA.Form)(c:PR k):
    List (Nat×PR k)→PR k
  | []=>c
  | (x,n)::more=>
    let body:=closeTemplate (more.map Prod.fst) p
    let y:=add o (inc (templateSizeCode body))
    let q:=templateForm o (updateTemplateEnv E x (mkVar y)) body
    templateTermSpecialize o (updateTemplateEnv E x n) p (instTermProof y q c n) more

theorem templateTermSpecializeValid (o:PR k)(E:Nat→PR k)(p:PALogic.Spec.PA.Form)(c:PR k)
    (args:List (Nat×PR k))(v:Fin k→M)
    (hE:LowTemplateEnv o E v)
    (ha:∀ a∈args,LowTerm o a.2 v)
    (hc:VProof (eval c v) (eval (templateForm o E (closeTemplate (args.map Prod.fst) p)) v)):
    VProof (eval (templateTermSpecialize o E p c args) v)
      (eval (templateForm o (termTemplateEnv args E) p) v) := by
  induction args generalizing E c with
  | nil=>exact hc
  | cons arg more ih=>
    rcases arg with ⟨x,n⟩
    have hn:=ha (x,n) (by simp)
    let body:=closeTemplate (more.map Prod.fst) p
    let y:=add o (inc (templateSizeCode body))
    let Evar:=updateTemplateEnv E x (mkVar y)
    let Enew:=updateTemplateEnv E x n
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
    have hsub:=templateSubHigh (Z:M) o y n Evar body v hev hn.1 hy
    have ee:eval (mkSubst q y n) v=eval (templateForm o Enew body) v:=by
      unfold q
      rw [hsub]
      apply canonicalFormulaEq (templateFormValid _ _ _ (fun i=>substTermCodeValid _ _ _ v hn.1 (hev i)) body)
        (templateFormValid _ _ _ (fun i=>(lowTemplateUpdate o E x n v hE hn i).1) body)
      rw [templateFormRaw (Z:M),templateFormRaw (Z:M)]
      apply congrArg (schemaNormEnv Z (eval o v) (ofPA body))
      funext i
      rw [substTermCodeRaw]
      unfold Evar updateTemplateEnv
      by_cases e:i=x
      · rw [ite_eq_left e,ite_eq_left e,rawVar]
        change at2 termSubPR (pairN Z (eval y v)) _=_
        rw [subVar,ite_eq_left rfl]
      · rw [ite_eq_right e,ite_eq_right e,termSubAbsent _ _ _ ((vTermIff _).mp (hE i).1).2 ((hE i).2 _ (by unfold y; rw [addE,incE]; exact nameAbove _ _ (Equations.nz _)))]
    have safe:at2 safePR (G (eval q v)) (pairN (eval y v) (G (eval n v)))≠Z:=by
      unfold q; rw [templateFormRaw (Z:M),schemaNormSafe (Z:M) (eval o v) (eval y v) (G (eval n v)) body _ hn.2]
      exact Equations.nz _
    have hall:VProof (eval c v) (eval (mkAll y q) v):=hc
    have hi:=instTermValid y q c n v hq hn.1 hall safe
    unfold instTermForm at hi
    rw [ee] at hi
    exact ih Enew (instTermProof y q c n) (lowTemplateUpdate o E x n v hE hn) (fun a h=>ha a (by simp [h])) hi
theorem lowNumeral (o n:PR k)(v:Fin k→M):LowTerm o (numeralAt n) v := by
  refine ⟨numeralAtValid _ _,fun y _=>?_⟩
  rw [numeralAtRaw,numeralNoVar]

theorem lowZero (o:PR k)(v:Fin k→M):LowTerm o mkZero v := by
  refine ⟨validZero _,fun y _=>?_⟩
  rw [rawZero]
  exact varZero y

theorem lowZeroEnv (o:PR k)(v:Fin k→M):LowTemplateEnv o zeroTemplateEnv v :=
  fun _=>lowZero o v

theorem lowVar (o x:PR k)(v:Fin k→M)(hx:eval x v≤ₚeval o v):
    LowTerm o (mkVar x) v := by
  refine ⟨validVar _ _,fun y hy=>?_⟩
  rw [rawVar]; change at2 varPR (pairN Z (eval x v)) y=Z; rw [varVar,ite_eq_right (Ne.symm (ltNe (ltOfLELT hx hy)))]

#print axioms lowVar
#print axioms templateTermSpecializeValid
end PALogic.Schematic.Numeric
