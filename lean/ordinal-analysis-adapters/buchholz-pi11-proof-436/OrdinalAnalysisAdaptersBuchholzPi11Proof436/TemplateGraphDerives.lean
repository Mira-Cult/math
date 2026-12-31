import OrdinalAnalysisAdaptersBuchholzPi11436.NamedAtoms
import PRAL2Bridge.PRAL2GraphBridge

/-! Proof-level alpha/substitution coherence for the actual odd-binder atom
templates. This is syntactic transport in the original ACA0 Hilbert calculus. -/
set_option autoImplicit false
set_option warningAsError true
namespace ParameterFreeReaders.ObjectID.Named
open L2Logic.L2
open L2Logic.ACA0.Context
open PALogic.Spec.PA PALogic.PAControls PALogic.PRRepresentation Aperture.Bridge

private theorem renameTermPlug (e f : Nat→NTerm) (a : NTerm) :
    L2Logic.ACA0.Context.renameTerm e (termPlug f a)=
      L2Logic.ACA0.Context.renameTerm (fun i=>L2Logic.ACA0.Context.renameTerm e (f i)) a := by
  induction a <;> simp_all [termPlug,L2Logic.ACA0.Context.renameTerm]

private theorem alphaEnvRename (e : Nat→NTerm) (r : Nat→Nat) (hr : Function.Injective r)
    (p : F) (n : Nat) : alphaEnv e (renameForm r p) n=alphaEnv (fun i=>e (r i)) p n := by
  induction p generalizing e n with
  | eq t u | lt t u | mem t _ =>
    simp [renameForm,renameTerm,alphaEnv,renameTermPlug,L2Logic.ACA0.Context.renameTerm]
  | imp p q ih jh=>simp [renameForm,alphaEnv,ih,jh]
  | neg p ih=>simp [renameForm,alphaEnv,ih]
  | all1 X p ih=>simp [renameForm,alphaEnv,ih]
  | all0 x p ih=>
    simp only [renameForm,alphaEnv,ih]
    have e' : (fun i=>updateEnv e (r x) (.var n) (r i))=updateEnv (fun i=>e (r i)) x (.var n) := by
      funext i
      by_cases h:i=x
      · simp [h,updateEnv]
      · have he : r i≠r x:=fun eq=>h (hr eq)
        simp [updateEnv,h,he]
    rw [e']

private theorem alphaEnvPlug (e f : Nat→NTerm) (p : F) (n : Nat)
    (safe : ∀ x∈boundNames p,∀ i, i≠x→x∉(f i).vars) :
    alphaEnv e (plug f p) n=alphaEnv (fun i=>L2Logic.ACA0.Context.renameTerm e (f i)) p n := by
  induction p generalizing e f n with
  | eq t u | lt t u | mem t _ => simp [plug,alphaEnv,renameTermPlug]
  | imp p q ih jh =>
    simp only [plug,alphaEnv]
    rw [ih e f n (fun x hx=>safe x (List.mem_append_left _ hx)),
      jh e f n (fun x hx=>safe x (List.mem_append_right _ hx))]
  | neg p ih=>exact congrArg L2Logic.L2.Form.neg (ih e f n safe)
  | all1 X p ih=>exact congrArg (Form.all1 X) (ih e f n safe)
  | all0 x p ih=>
    simp only [plug,alphaEnv]
    have hsafe : ∀ z∈boundNames p,∀ i,i≠z→z∉(keep f x i).vars := by
      intro z hz i ne
      by_cases h:i=x
      · subst i; simp [keep,PALogic.Spec.PA.Term.vars,Ne.symm ne]
      · exact (by simpa [keep,h] using safe z (List.mem_cons_of_mem _ hz) i ne)
    rw [ih (updateEnv e x (.var n)) (keep f x) (n+1) hsafe]
    have envEq : (fun i=>L2Logic.ACA0.Context.renameTerm (updateEnv e x (.var n)) (keep f x i))=
        updateEnv (fun i=>L2Logic.ACA0.Context.renameTerm e (f i)) x (.var n) := by
      funext i
      by_cases h:i=x
      · subst i; simp [keep,updateEnv,L2Logic.ACA0.Context.renameTerm]
      · simp only [keep,updateEnv,h,ite_false]
        exact termRenameUpdate e (f i) x (.var n) (safe x (by simp [boundNames]) i h)
    rw [envEq]

theorem plugOddAlpha (p : F) (f : Nat→NTerm) (n : Nat)
    (even : ∀ i v,v∈(f i).vars→v%2=0) :
    alphaEnv PALogic.Spec.PA.Term.var (plug f (oddify p)) n=alphaEnv (fun i=>f (2*i+1)) p n := by
  have safe : ∀ x∈boundNames (oddify p),∀ i,i≠x→x∉(f i).vars := by
    intro x hx i _ hv
    have he:=even i x hv
    unfold oddify at hx
    rw [boundRename] at hx
    obtain ⟨v,_,rfl⟩:=List.mem_map.mp hx
    omega
  rw [alphaEnvPlug PALogic.Spec.PA.Term.var f (oddify p) n safe]
  have e : (fun i=>L2Logic.ACA0.Context.renameTerm PALogic.Spec.PA.Term.var (f i))=f:=funext (fun i=>renameTermId (f i))
  rw [e]
  exact alphaEnvRename f (fun i=>2*i+1) (by intro a b h; change 2*a+1=2*b+1 at h; omega) p n

variable {T : F→Prop} {Γ : List F}

/-- Original graph formula specialized to even free numeric names has
the same canonical alpha normal form as the actual atom template. -/
theorem graphOddPlugDerives {k : Nat} (g : PR k) (v : Fin k→Nat) (out : NTerm)
    (f : Nat→NTerm) (even : ∀ i z,z∈(f i).vars→z%2=0)
    (closed : ∀ z,z∉out.vars) :
    D T Γ (plug f (oddify (graph g (fun i=>.var (v i)) out))) ↔
      D T Γ (graph g (fun i=>f (2*v i+1)) out) := by
  let P:=plug f (oddify (graph g (fun i=>.var (v i)) out))
  let Q:=graph g (fun i=>f (2*v i+1)) out
  let used:=P.freeNumVars++boundNums P++Q.freeNumVars++boundNums Q
  let n:=PALogic.PAControls.freshVar used
  have low (z : Nat) (h : z∈used) : z<n:=by
    unfold n PALogic.PAControls.freshVar
    have :=PALogic.PAControls.le_maxVar h
    omega
  have hp : NamesBelow P n:=fun z h=>low z (by rcases List.mem_append.mp h with h|h <;> simp [used,h])
  have hq : NamesBelow Q n:=fun z h=>low z (by rcases List.mem_append.mp h with h|h <;> simp [used,h])
  have e : alphaNormalize P n=alphaNormalize Q n := by
    rw [← alphaEnvIdentity _ _ hp,← alphaEnvIdentity _ _ hq]
    change alphaEnv PALogic.Spec.PA.Term.var (plug f (oddify (graph g (fun i=>.var (v i)) out))) n=_
    rw [plugOddAlpha _ _ _ even]
    apply compileAlpha
    · intro i; simp [L2Logic.ACA0.Context.renameTerm,renameTermId]
    · apply renameTermCongr
      intro z h; exact False.elim (closed z h)
  exact ⟨alphaTransport hp hq e,alphaTransport hq hp e.symm⟩

#print axioms graphOddPlugDerives
end ParameterFreeReaders.ObjectID.Named
