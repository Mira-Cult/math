import OrdinalAnalysisAdaptersPASchematic436.FixedTemplateCode
import OrdinalAnalysisAdaptersPASchematic436.GraphRuleCertificates
import OrdinalAnalysisAdaptersPAModel436.BooleanProofLogic
import OrdinalAnalysisAdaptersPAModel436.NumeralEqualityLogic

/-! Exact normalized form parity for the actual fixed PA graph
representation closure laws. The term environment is arbitrary valid
model syntax; numerical specialization and recursive assembly use this
same exact source graph compiler. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
namespace PALogic.Schematic.Numeric
open Aperture.PRA Aperture.PRA.Packed Aperture.Bridge Aperture.Code
open PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.Certificate.NumericalCheck PALogic.Spec.PA.Certificate.NumericalCheck.Model
open PALogic.PRRepresentation PALogic.Spec.TraceEncoding
open L2Logic.L2 L2Logic.ACA0.Context
open scoped Aperture.PRA.Packed
variable {M : Type} [Ops M] [Aperture.PRA.Model M] {k : Nat}

theorem templateGraphEq {m : Nat} (p : PR m) (o : PR k) (E : Nat→PR k) (ts : Fin m→NTerm) (u : NTerm) (v : Fin k→M)
    (hE : ∀ i,VTerm (eval (E i) v)) :
    eval (templateForm o E (PALogic.PRRepresentation.compile p ts u)) v =
      eval (graphTemplate p o (fun i=>templateTerm E (ts i)) (templateTerm E u)) v := by
  apply canonicalFormulaEq (templateFormValid _ _ _ hE _) (graphTemplateValid _ _ _ _ _ (fun i=>templateTermValid _ _ hE _) (templateTermValid _ _ hE _))
  rw [templateFormRaw (Z:M),graphTemplateRaw _ _ _ _ _ Z]
  change schemaNormEnv Z (eval o v) (graph p ts u) (fun i=>G (eval (E i) v))=_
  rw [schemaGraphPattern]
  simp only [templateTermRaw]

theorem impCodeCongr {p p' q q' : PR k} (v : Fin k→M)
    (hp : eval p v=eval p' v) (hq : eval q v=eval q' v) :
    eval (mkImp p q) v=eval (mkImp p' q') v := by
  simp only [mkImp,canonFE,imp,binModel,rawModel,hp,hq]

theorem negCodeCongr {p q : PR k} (v : Fin k→M) (h : eval p v=eval q v) :
    eval (mkNeg p) v=eval (mkNeg q) v := by
  simp only [mkNeg,canonFE,neg,taggedModel,rawModel,h]

def graphConjCode : List (PR k)→PR k
  | []=>mkEq mkZero mkZero
  | [f]=>f
  | f::fs=>mkAnd f (graphConjCode fs)

theorem templateConjCode (o : PR k) (E : Nat→PR k) (ps : List PALogic.Spec.PA.Form) :
    templateForm o E (conjList ps)=graphConjCode (ps.map (templateForm o E)) := by
  induction ps with
  | nil=>rfl
  | cons p ps ih=>
    cases ps with
    | nil=>rfl
    | cons q qs=>
      change mkAnd (templateForm o E p) (templateForm o E (conjList (q::qs))) =
        mkAnd (templateForm o E p) (graphConjCode ((q::qs).map (templateForm o E)))
      rw [ih]

theorem graphConjCodeCongr {α : Type} (xs : List α) (f g : α→PR k) (v : Fin k→M)
    (h : ∀ i∈xs,eval (f i) v=eval (g i) v) :
    eval (graphConjCode (xs.map f)) v=eval (graphConjCode (xs.map g)) v := by
  induction xs with
  | nil=>rfl
  | cons a xs ih=>
    cases xs with
    | nil=>exact h a (by simp)
    | cons b bs=>
      change eval (mkAnd (f a) (graphConjCode ((b::bs).map f))) v =
        eval (mkAnd (g a) (graphConjCode ((b::bs).map g))) v
      unfold mkAnd
      apply negCodeCongr
      apply impCodeCongr
      · exact h a (by simp)
      · apply negCodeCongr
        exact ih (fun i hi=>h i (List.mem_cons_of_mem _ hi))

def graphZeroInstance {m : Nat} (o : PR k) (E : Nat→PR k) (b : PR m) (s : PR (m+2)) : PR k :=
  mkImp (graphTemplate b o (fun i=>E i.val) (E m))
    (graphTemplate (.recN b s) o (Fin.cases mkZero (fun i=>E i.val)) (E m))

theorem graphZeroInstanceEq {m : Nat} (o : PR k) (E : Nat→PR k) (b : PR m) (s : PR (m+2)) (v : Fin k→M)
    (hE : ∀ i,VTerm (eval (E i) v)) :
    eval (templateForm o E (graphZeroBody b s)) v=eval (graphZeroInstance o E b s) v := by
  unfold graphZeroBody graphZeroInstance
  rw [templateForm]
  apply impCodeCongr
  · exact templateGraphEq b o E _ _ v hE
  · have h := templateGraphEq (.recN b s) o E (Fin.cases .zero (fun i:Fin m=>PALogic.Spec.PA.Term.var i.val)) (.var m) v hE
    have e : (fun i=>templateTerm E (Fin.cases .zero (fun i:Fin m=>PALogic.Spec.PA.Term.var i.val) i)) =
        Fin.cases mkZero (fun i:Fin m=>E i.val) := by
      funext i
      exact Fin.cases rfl (fun _=>rfl) i
    rw [e] at h
    exact h

def graphSuccInstance {m : Nat} (o : PR k) (E : Nat→PR k) (b : PR m) (s : PR (m+2)) : PR k :=
  let ts : Fin m→PR k := fun i=>E i.val
  let n := E m
  let u := E (m+1)
  let out := E (m+2)
  mkImp (graphTemplate (.recN b s) o (Fin.cases n ts) u)
    (mkImp (graphTemplate s o (Fin.cases u (Fin.cases n ts)) out)
      (graphTemplate (.recN b s) o (Fin.cases (mkSucc n) ts) out))

theorem graphSuccInstanceEq {m : Nat} (o : PR k) (E : Nat→PR k) (b : PR m) (s : PR (m+2)) (v : Fin k→M)
    (hE : ∀ i,VTerm (eval (E i) v)) :
    eval (templateForm o E (graphSuccBody b s)) v=eval (graphSuccInstance o E b s) v := by
  unfold graphSuccBody graphSuccInstance
  rw [templateForm,templateForm]
  apply impCodeCongr
  · have h := templateGraphEq (.recN b s) o E (Fin.cases (.var m) (fun i:Fin m=>PALogic.Spec.PA.Term.var i.val)) (.var (m+1)) v hE
    have e : (fun i=>templateTerm E (Fin.cases (.var m) (fun i:Fin m=>PALogic.Spec.PA.Term.var i.val) i)) =
        Fin.cases (E m) (fun i:Fin m=>E i.val) := by funext i;exact Fin.cases rfl (fun _=>rfl) i
    rw [e] at h;exact h
  · apply impCodeCongr
    · have h := templateGraphEq s o E (Fin.cases (.var (m+1)) (Fin.cases (.var m) (fun i:Fin m=>PALogic.Spec.PA.Term.var i.val))) (.var (m+2)) v hE
      have e : (fun i=>templateTerm E (Fin.cases (.var (m+1)) (Fin.cases (.var m) (fun i:Fin m=>PALogic.Spec.PA.Term.var i.val)) i)) =
          Fin.cases (E (m+1)) (Fin.cases (E m) (fun i:Fin m=>E i.val)) := by
        funext i;exact Fin.cases rfl (fun j=>Fin.cases rfl (fun _=>rfl) j) i
      rw [e] at h;exact h
    · have h := templateGraphEq (.recN b s) o E (Fin.cases (.succ (.var m)) (fun i:Fin m=>PALogic.Spec.PA.Term.var i.val)) (.var (m+2)) v hE
      have e : (fun i=>templateTerm E (Fin.cases (.succ (.var m)) (fun i:Fin m=>PALogic.Spec.PA.Term.var i.val) i)) =
          Fin.cases (mkSucc (E m)) (fun i:Fin m=>E i.val) := by funext i;exact Fin.cases rfl (fun _=>rfl) i
      rw [e] at h;exact h

def graphCompInstance {m n : Nat} (o : PR k) (E : Nat→PR k) (f : PR n) (gs : Fin n→PR m) : PR k :=
  let ts : Fin m→PR k := fun i=>E i.val
  let zs : Fin n→PR k := fun j=>E (m+j.val)
  let out := E (m+n)
  mkImp (graphConjCode (List.ofFn fun j=>graphTemplate (gs j) o ts (zs j)))
    (mkImp (graphTemplate f o zs out) (graphTemplate (.comp f gs) o ts out))

theorem graphCompInstanceEq {m n : Nat} (o : PR k) (E : Nat→PR k) (f : PR n) (gs : Fin n→PR m) (v : Fin k→M)
    (hE : ∀ i,VTerm (eval (E i) v)) :
    eval (templateForm o E (graphCompBody f gs)) v=eval (graphCompInstance o E f gs) v := by
  unfold graphCompBody graphCompInstance
  rw [templateForm,templateForm]
  apply impCodeCongr
  · rw [templateConjCode,List.map_ofFn]
    -- Reexpress both literal lists as the same finite index roster.
    have eq1 : (List.ofFn fun j:Fin n=>templateForm o E (PALogic.PRRepresentation.compile (gs j) (fun i=>.var i.val) (.var (m+j.val)))) =
      (List.ofFn fun j:Fin n=>j).map (fun j=>templateForm o E (PALogic.PRRepresentation.compile (gs j) (fun i=>.var i.val) (.var (m+j.val)))) := by rw [List.map_ofFn]; rfl
    have eq2 : (List.ofFn fun j:Fin n=>graphTemplate (gs j) o (fun i=>E i.val) (E (m+j.val))) =
      (List.ofFn fun j:Fin n=>j).map (fun j=>graphTemplate (gs j) o (fun i=>E i.val) (E (m+j.val))) := by rw [List.map_ofFn]; rfl
    change eval (graphConjCode (List.ofFn fun j:Fin n=>templateForm o E
      (PALogic.PRRepresentation.compile (gs j) (fun i=>.var i.val) (.var (m+j.val))))) v =
      eval (graphConjCode (List.ofFn fun j:Fin n=>graphTemplate (gs j) o (fun i=>E i.val) (E (m+j.val)))) v
    rw [eq1,eq2]
    apply graphConjCodeCongr
    intro i _
    exact templateGraphEq (gs i) o E _ _ v hE
  · apply impCodeCongr
    · exact templateGraphEq f o E _ _ v hE
    · exact templateGraphEq (.comp f gs) o E _ _ v hE

#print axioms graphZeroInstanceEq
#print axioms graphSuccInstanceEq
#print axioms graphCompInstanceEq
end PALogic.Schematic.Numeric
