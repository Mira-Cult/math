import OrdinalAnalysisAdaptersBuchholzPi11436.NamedAtoms
import L2Logic.IndexedSemantics

/-! Exact semantics of the hygienic atom-template operations used by
the literal proof backend. -/
set_option autoImplicit false
namespace ParameterFreeReaders.ObjectID.Named
open L2Logic.L2 L2Logic.Indexed
open PALogic.Spec.PA (Env)
open Aperture.Bridge Aperture.Code

theorem termPlugEval (f : Nat→NTerm) (t : NTerm) (a : Env) :
    (termPlug f t).eval a=t.eval (fun x=>(f x).eval a) := by
  induction t <;> simp_all [termPlug,PALogic.Spec.PA.Term.eval]

theorem renameFormHolds {U : Type} (M : U→Nat→Prop) (s : IndexEnv U)
    (r : Nat→Nat) (injective : Function.Injective r) (p : F) (a : Env) :
    (renameForm r p).holdsIndexed M a s ↔ p.holdsIndexed M (a∘r) s := by
  induction p generalizing a s with
  | eq t u | lt t u | mem t _ =>
    simp [renameForm,renameTerm,Form.holdsIndexed,termPlugEval,PALogic.Spec.PA.Term.eval,Function.comp_def]
  | imp p q ih jh => simp [renameForm,Form.holdsIndexed,ih,jh]
  | neg p ih => simp [renameForm,Form.holdsIndexed,ih]
  | all1 X p ih => simp [renameForm,Form.holdsIndexed,ih]
  | all0 x p ih =>
    simp only [renameForm,Form.holdsIndexed,ih]
    apply forall_congr' fun v=>?_
    have eq : (a.update (r x) v)∘r=PALogic.Spec.PA.Env.update (a∘r) x v := by
      funext y
      by_cases he : y=x
      · subst y; simp [PALogic.Spec.PA.Env.update]
      · have hre : r y≠r x := fun h=>he (injective h)
        simp [PALogic.Spec.PA.Env.update,he,hre]
    rw [eq]

def Hygienic (f : Nat→NTerm) : Prop :=
  ∀ j z, z∈(f j).vars → z%2≠0 → z=j

private theorem keepHygienic {f : Nat→NTerm} (hf : Hygienic f) (x : Nat) :
    Hygienic (keep f x) := by
  intro j z hz ho
  by_cases h : j=x
  · simpa [keep,h,PALogic.Spec.PA.Term.vars] using hz
  · exact hf j z (by simpa [keep,h] using hz) ho

theorem plugHolds {U : Type} (M : U→Nat→Prop) (s : IndexEnv U)
    (p : F) (f : Nat→NTerm) (hf : Hygienic f)
    (odd : ∀ x∈boundNames p,x%2≠0) (a : Env) :
    (plug f p).holdsIndexed M a s ↔ p.holdsIndexed M (fun x=>(f x).eval a) s := by
  induction p generalizing f a s with
  | eq t u | lt t u | mem t _ => simp [plug,Form.holdsIndexed,termPlugEval]
  | imp p q ih jh =>
    simp only [plug,Form.holdsIndexed]
    rw [ih s f hf (fun x hx=>odd x (List.mem_append_left _ hx)) a,
      jh s f hf (fun x hx=>odd x (List.mem_append_right _ hx)) a]
  | neg p ih => simp [plug,Form.holdsIndexed,ih _ f hf odd]
  | all1 X p ih => simp [plug,Form.holdsIndexed,ih _ f hf odd]
  | all0 x p ih =>
    simp only [plug,Form.holdsIndexed]
    have ho : x%2≠0 := odd x (by simp [boundNames])
    have hb : ∀ x∈boundNames p,x%2≠0 := fun y hy=>odd y (List.mem_cons_of_mem _ hy)
    apply forall_congr' fun v=>?_
    rw [ih s (keep f x) (keepHygienic hf x) hb]
    have eq : (fun j=>((keep f x) j).eval (a.update x v))=
        PALogic.Spec.PA.Env.update (fun j=>(f j).eval a) x v := by
      funext j
      by_cases h : j=x
      · subst j; simp [keep,PALogic.Spec.PA.Term.eval,PALogic.Spec.PA.Env.update]
      · have hn : x∉(f j).vars := fun h'=>h (hf j x h' ho).symm
        simp [keep,h,PALogic.Spec.PA.Env.update,PALogic.PATrace.eval_update_of_not_mem a (f j) x v hn]
    rw [eq]

private theorem inputHygienic (ts : List NTerm) (ge : good ts) :
    Hygienic (inputTerms ts) := by
  intro j z hz ho
  unfold inputTerms at hz
  cases h:ts[j/2]? with
  | none => simp [h,PALogic.Spec.PA.Term.vars] at hz
  | some t =>
    exact False.elim (ho (ge t (List.mem_of_getElem? h) z (by simpa [h] using hz)))

private theorem oddifyBinders (p : F) : ∀ x∈boundNames (oddify p),x%2≠0 := by
  intro x hx
  rw [oddify,boundRename] at hx
  obtain ⟨y,hy,rfl⟩:=List.mem_map.mp hx
  omega

def inputEnv (ts : List NTerm) (a : Env) : Env := fun i=>(ts[i]?.getD .zero).eval a

/-- The concrete plugged atom evaluates precisely as its undecorated
numeric template under the actual argument values. -/
theorem atomTemplateHolds {U : Type} (M : U→Nat→Prop) (s : IndexEnv U)
    (other : PR 2) (i : Nat) (ts : List NTerm) (ge : good ts) (a : Env) :
    (atomFormula other i ts).holdsIndexed M a s ↔
      (template other i ts.length).holdsIndexed M (inputEnv ts a) s := by
  unfold atomFormula
  rw [plugHolds M s _ _ (inputHygienic ts ge) (oddifyBinders _)]
  rw [oddify,renameFormHolds M s _ (by intro x y h; change 2*x+1=2*y+1 at h; omega)]
  have eq : (fun x=>(inputTerms ts x).eval a)∘(fun x=>2*x+1)=inputEnv ts a := by
    funext x
    unfold Function.comp inputTerms inputEnv
    have he : (2*x+1)/2=x := by omega
    change (ts[(2*x+1)/2]?.getD .zero).eval a=(ts[x]?.getD .zero).eval a
    rw [he]
  rw [eq]

#print axioms atomTemplateHolds
end ParameterFreeReaders.ObjectID.Named
