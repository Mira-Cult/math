import OrdinalAnalysisAdaptersPASchematic436.SchemaAlphaSource
import L2Logic.PRGraphTransport

/-! The exact existing PA PR-representation graph compiler, with
arbitrary model numerical terms as parameters. Its canonical logical
normal form depends only on those raw term values, not on any
surrounding source binder allocation. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option linter.unusedSectionVars false
namespace PALogic.Schematic.Numeric
open Aperture.PRA Aperture.PRA.Packed Aperture.Bridge Aperture.Code
open PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.Certificate.NumericalCheck.Model
open L2Logic.L2 L2Logic.ACA0.Context PALogic.PAControls
open scoped Aperture.PRA.Packed
attribute [local instance] Classical.propDecidable
variable {M : Type} [Ops M] [Aperture.PRA.Model M]

theorem schemaSizePAIndep (a b : M) (p : PALogic.Spec.PA.Form) :
    schemaSize a (ofPA p)=schemaSize b (ofPA p) := by
  induction p with
  | eq=>rfl
  | lt=>rfl
  | imp p q ih jh=>rw [ofPA,schemaSize,schemaSize,ih,jh]
  | neg p ih=>rw [ofPA,schemaSize,schemaSize,ih]
  | all x p ih=>rw [ofPA,schemaSize,schemaSize,ih]

theorem schemaNormPAIndep (a b o : M) (p : PALogic.Spec.PA.Form) (E : Nat→M) :
    schemaNormEnv a o (ofPA p) E=schemaNormEnv b o (ofPA p) E := by
  induction p generalizing E with
  | eq=>rfl
  | lt=>rfl
  | imp p q ih jh=>rw [ofPA,schemaNormEnv,schemaNormEnv,ih,jh]
  | neg p ih=>rw [ofPA,schemaNormEnv,schemaNormEnv,ih]
  | all x p ih=>rw [ofPA,schemaNormEnv,schemaNormEnv,schemaSizePAIndep a b p,ih]

def graphArgMap {m : Nat} (ts : Fin m→NTerm) (u : NTerm) (i : Nat) : NTerm :=
  if h : i<m then ts ⟨i,h⟩ else if i=m then u else .zero
def graphArgVals {m : Nat} (ts : Fin m→M) (u : M) (i : Nat) : M :=
  if h : i<m then ts ⟨i,h⟩ else if i=m then u else pairN (lit 1) Z

def graphPattern {m : Nat} (p : PR m) : Form :=
  graph p (fun i=>.var i.val) (.var m)

theorem graphArgMapEq {m : Nat} (ts : Fin m→NTerm) (u : NTerm) (E : Nat→M) :
    (fun i=>termEnv E (graphArgMap ts u i)) =
      graphArgVals (fun i=>termEnv E (ts i)) (termEnv E u) := by
  funext i
  unfold graphArgMap graphArgVals
  split <;> rename_i h
  · rfl
  · split <;> rfl

theorem schemaGraphPattern {m : Nat} (a o : M) (p : PR m) (ts : Fin m→NTerm) (u : NTerm) (E : Nat→M) :
    schemaNormEnv a o (graph p ts u) E =
      schemaNormEnv a o (graphPattern p) (graphArgVals (fun i=>termEnv E (ts i)) (termEnv E u)) := by
  let e := graphArgMap ts u
  let P := graph p ts u
  let Q := graphPattern p
  let vars := P.freeNumVars ++ Q.freeNumVars.flatMap (fun i=>(e i).vars)
  let n := freshVar vars
  have fresh (i : Nat) (h : i∈vars) : i<n := by
    unfold n freshVar
    exact Nat.lt_succ_of_le (le_maxVar h)
  have hP : ∀ i∈P.freeNumVars,∀ j∈((PALogic.Spec.PA.Term.var i).vars),j<n := by
    intro i hi j hj
    simp only [PALogic.Spec.PA.Term.vars,List.mem_singleton] at hj
    rw [hj]
    exact fresh _ (List.mem_append_left _ hi)
  have hQ : ∀ i∈Q.freeNumVars,∀ j∈(e i).vars,j<n := by
    intro i hi j hj
    exact fresh _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨i,hi,hj⟩))
  have hA : alphaEnv PALogic.Spec.PA.Term.var P n=alphaEnv e Q n := by
    apply compileAlpha p
    · intro i
      rw [renameTermId,renameTerm]
      unfold e graphArgMap
      rw [dite_eq_left i.isLt]
    · rw [renameTermId,renameTerm]
      unfold e graphArgMap
      rw [dite_eq_right (Nat.lt_irrefl _),ite_eq_left rfl]
  have eq1 := schemaNormAlphaEnv a o P PALogic.Spec.PA.Term.var n E hP
  have eq2 := schemaNormAlphaEnv a o Q e n E hQ
  rw [hA,eq2] at eq1
  change schemaNormEnv a o Q (fun i=>termEnv E (e i)) =
    schemaNormEnv a o P E at eq1
  rw [←eq1]
  exact congrArg (schemaNormEnv a o Q) (graphArgMapEq ts u E)

theorem schemaGraphCongr {m : Nat} (a b o : M) (p : PR m)
    (ts us : Fin m→NTerm) (u v : NTerm) (E E' : Nat→M)
    (h : ∀ i,termEnv E (ts i)=termEnv E' (us i)) (he : termEnv E u=termEnv E' v) :
    schemaNormEnv a o (graph p ts u) E=schemaNormEnv b o (graph p us v) E' := by
  rw [schemaGraphPattern,schemaGraphPattern]
  have eq : (fun i=>termEnv E (ts i))=(fun i=>termEnv E' (us i)) := funext h
  rw [eq,he]
  apply schemaNormPAIndep

theorem schemaGraphSize {m : Nat} (a b : M) (p : PR m) (ts us : Fin m→NTerm) (u v : NTerm) :
    schemaSize a (graph p ts u)=schemaSize b (graph p us v) := by
  let e := graphArgMap ts u
  let e' := graphArgMap us v
  let P := graphPattern p
  have hA : ∀ (e : Nat→NTerm) (ts : Fin m→NTerm) (u : NTerm),
      (∀ i,e i.val=ts i) → e m=u →
      alphaEnv PALogic.Spec.PA.Term.var (graph p ts u) 0=alphaEnv e P 0 := by
    intro E T U h he
    apply compileAlpha p
    · intro i;rw [renameTermId,renameTerm,h i]
    · rw [renameTermId,renameTerm,he]
  have ep := hA e ts u (fun i=>by unfold e graphArgMap;rw [dite_eq_left i.isLt]) (by unfold e graphArgMap;rw [dite_eq_right (Nat.lt_irrefl _),ite_eq_left rfl])
  have eq := hA e' us v (fun i=>by unfold e' graphArgMap;rw [dite_eq_left i.isLt]) (by unfold e' graphArgMap;rw [dite_eq_right (Nat.lt_irrefl _),ite_eq_left rfl])
  calc
    schemaSize a (graph p ts u) = schemaSize a (alphaEnv PALogic.Spec.PA.Term.var (graph p ts u) 0) := (schemaSizeAlphaEnv _ _ _ _).symm
    _ = schemaSize a (alphaEnv e P 0) := congrArg (schemaSize a) ep
    _ = schemaSize a P := schemaSizeAlphaEnv _ _ _ _
    _ = schemaSize b P := schemaSizePAIndep _ _ _
    _ = schemaSize b (alphaEnv e' P 0) := (schemaSizeAlphaEnv _ _ _ _).symm
    _ = schemaSize b (alphaEnv PALogic.Spec.PA.Term.var (graph p us v) 0) := congrArg (schemaSize b) eq.symm
    _ = schemaSize b (graph p us v) := schemaSizeAlphaEnv _ _ _ _

#print axioms schemaGraphCongr
#print axioms schemaGraphSize
end PALogic.Schematic.Numeric
