import OrdinalAnalysisAdaptersPAClockReflection436.PRGraphSoundModelBase

/-! Soundness of the actual PR graph composition syntax in any PRA model. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
namespace PALogic.PRRepresentation.Model
open PALogic.Spec.PA PALogic.Spec.TraceEncoding
open PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.NumericSyntax.Model.General
open Aperture.PRA Aperture.PRA.Packed Aperture.Code Aperture.Bridge
open scoped Aperture.PRA.Packed
variable {M : Type} [Ops M] [Aperture.PRA.Model M]
attribute [local instance] Classical.propDecidable
local notation "H" => General.Form.holds
local notation "V" => termValueM
local notation "E" => General.Env M

def assignM {m : Nat} (env : E) (lo : Nat) (vs : Fin m→M) : E :=
  fun x => if h : lo≤x ∧ x<lo+m then vs ⟨x-lo,by omega⟩ else env x

theorem assignZeroM (env : E) (lo : Nat) (vs : Fin 0→M) : assignM env lo vs=env := by
  funext x
  unfold assignM
  split
  · omega
  · rfl

theorem assignSuccM {m : Nat} (env : E) (lo : Nat) (v : M) (vs : Fin m→M) :
    assignM (env.update lo v) (lo+1) vs=assignM env lo (push v vs) := by
  funext x
  by_cases h : x=lo
  · subst x
    simp [assignM,General.Env.update,push,show ¬lo+1≤lo by omega]
  · by_cases h' : lo+1≤x ∧ x<lo+1+m
    · have h'' : lo≤x ∧ x<lo+(m+1) := by omega
      unfold assignM
      rw [dite_eq_left h',dite_eq_left h'']
      have idx : (⟨x-lo,by omega⟩ : Fin (m+1))=(⟨x-(lo+1),by omega⟩ : Fin m).succ := by
        apply Fin.ext;simp;omega
      rw [idx];rfl
    · have h'' : ¬ (lo≤x ∧ x<lo+(m+1)) := by omega
      simp [assignM,h',h'',General.Env.update,h]

theorem quantifyExactM (m lo : Nat) (p : Form) (env : E) :
    H env (quantify lo m p) ↔ ∃ vs : Fin m→M, H (assignM env lo vs) p := by
  induction m generalizing lo env with
  | zero =>
    simp only [quantify,assignZeroM]
    exact ⟨fun h=>⟨Fin.elim0,h⟩,fun ⟨_,h⟩=>h⟩
  | succ m ih=>
    rw [quantify,exH]
    simp only [ih]
    constructor
    · rintro ⟨v,vs,h⟩;exact ⟨push v vs,by simpa only [assignSuccM] using h⟩
    · rintro ⟨vs,h⟩
      refine ⟨vs 0,fun i=>vs i.succ,?_⟩
      rw [assignSuccM]
      have e : push (vs 0) (fun i=>vs i.succ)=vs := by funext i;exact Fin.cases rfl (fun _=>rfl) i
      rwa [e]

theorem readAssignM {m : Nat} (env : E) (lo : Nat) (vs : Fin m→M) (i : Fin m) :
    V (assignM env lo vs) (.var (lo+i.val))=vs i := by
  simp only [termValueM,assignM]
  have h : lo≤lo+i.val ∧ lo+i.val<lo+m := by omega
  rw [dite_eq_left h]
  congr
  omega

theorem evalAssignM {m : Nat} (env : E) (lo : Nat) (vs : Fin m→M) (t : Term)
    (lt : ∀ x∈t.vars,x<lo) : V (assignM env lo vs) t=V env t := by
  induction t with
  | var x =>
    have h := lt x (by simp [Term.vars])
    simp [termValueM,assignM,show ¬lo≤x by omega]
  | zero=>rfl
  | succ t ih=>simp [termValueM,ih (by simpa [Term.vars] using lt)]
  | add t u ih jh=>
    simp [Term.vars] at lt
    simp [termValueM,ih (fun x h=>lt x (.inl h)),jh (fun x h=>lt x (.inr h))]
  | mul t u ih jh=>
    simp [Term.vars] at lt
    simp [termValueM,ih (fun x h=>lt x (.inl h)),jh (fun x h=>lt x (.inr h))]

theorem conjListH (fs : List Form) (e:E) : H e (conjList fs) ↔ ∀ f∈fs,H e f := by
  induction fs with
  | nil => simp [conjList,Form.top,General.Form.holds]
  | cons f fs ih=>
    cases fs with
    | nil=>simp [conjList]
    | cons q qs=>
      change H e (.and f (conjList (q::qs))) ↔ _
      rw [andH,ih];simp

theorem compSound {n m : Nat} {f : PR m} {g : Fin m→PR n}
    {cf : (Fin m→Term)→Term→Form} {cg : Fin m→(Fin n→Term)→Term→Form}
    (rf : RepresentsSound (M:=M) f cf) (rg : ∀ i, RepresentsSound (M:=M) (g i) (cg i)) :
    RepresentsSound (M:=M) (.comp f g) (compSyntax cf cg) := by
  intro ts out env h
  let lo:=bound ts out
  let zs : Fin m→Term := fun i=>.var (lo+i.val)
  let P:=cf zs out
  let Q (i : Fin m):=cg i ts (zs i)
  change H env (quantify lo m (.and (conjList (List.ofFn Q)) P)) at h
  rw [quantifyExactM] at h
  simp only [andH,conjListH] at h
  obtain ⟨vs,hqs,hp⟩:=h
  have vals : ∀ i,Aperture.PRA.eval (g i) (fun j=>V env (ts j))=vs i := by
    intro i
    have h := rg i ts (zs i) (assignM env lo vs) (hqs (Q i) (by simp))
    simpa only [zs,readAssignM,evalAssignM env lo vs _ (boundArg ts out _)] using h
  have eq := rf zs out (assignM env lo vs) hp
  simp only [zs,readAssignM,evalAssignM env lo vs _ (boundOut ts out)] at eq
  rw [Equations.comp,funext vals];exact eq

#print axioms compSound
end PALogic.PRRepresentation.Model
