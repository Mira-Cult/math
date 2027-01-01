import ParameterFreeReadersPhysicalRank.CPS.PrimitiveAnnotatedIR
import ParameterFreeReadersPhysicalRank.CPS.PRStream
namespace ParameterFreeReaders.PhysicalPlacement
open Aperture.Graded.Port Aperture.Bridge Aperture.Pure.LazyCPS
set_option autoImplicit false
set_option linter.unusedSimpArgs false
local infixr:55 " ⇒ " => Form.arr
local infixl:65 " @@" => IR.app

def namedCodeArgs (d c : Nat) : IRArg 3 :=
  Fin.cases (fun k=>numIR (d+2+k) c)
    (Fin.cases (fun _=>.var d N) (Fin.cases (fun _=>.var (d+1) N) Fin.elim0))

theorem namedCodeArgsForm (d c : Nat) : ∀ i k, (namedCodeArgs d c i k).form=N := by
  intro i k
  refine Fin.cases ?_ (fun i=>Fin.cases ?_ (fun i=>Fin.cases ?_ (fun t=>Fin.elim0 t) i) i) i
  · exact numIRForm _ _
  · rfl
  · rfl

theorem namedCodeArgsRel (d c : Nat) :
    IRSyntaxRel (d+2) (namedCodeArgs d c) (PRSource.codeArgs c) := by
  intro i k
  refine Fin.cases ?_ (fun i=>Fin.cases ?_ (fun i=>Fin.cases ?_ (fun t=>Fin.elim0 t) i) i) i
  · exact numIRErase _ _
  · simp only [namedCodeArgs,PRSource.codeArgs,Fin.cases_succ,Fin.cases_zero]
    rw [eraseVarAt _ _ _ (by omega)]
    congr 2; omega
  · simp only [namedCodeArgs,PRSource.codeArgs,Fin.cases_succ,Fin.cases_zero]
    rw [eraseVarAt _ _ _ (by omega)]
    congr 2; omega

def dispatchIR (p : PR 3) (d c : Nat) : IR :=
  prIR p (namedCodeArgs d c) (d+2) 0

theorem dispatchIRForm (p : PR 3) (d c : Nat) : (dispatchIR p d c).form=N :=
  prIRForm _ _ _ _ (namedCodeArgsForm d c)

theorem dispatchIRErase (p : PR 3) (d c : Nat) :
    eraseCBV (namesAt (d+2)) (dispatchIR p d c)=some (PRSource.dispatchBody p c) :=
  prIRErase _ _ _ _ (namedCodeArgsRel d c) 0

def renameBind (σ : Nat→Nat) (i d : Nat) : Nat→Nat :=
  fun j=>if i=j then d else σ j

/-- Annotated Church elaboration of the actual source IR, with the
entire literal PR3 numerical dispatcher inlined structurally.
All original annotation forms are retained. New names are fresh
by construction, relative to the scoped naming depth. -/
def churchDispatch (p : PR 3) (σ : Nat→Nat) (d : Nat) : IR→IR
  | .var i a => .var (σ i) a
  | .lam i a t=>.lam d a (churchDispatch p (renameBind σ i d) (d+1) t)
  | .app f x=>.app (churchDispatch p σ d f) (churchDispatch p σ d x)
  | .gen stored t=>.gen stored (churchDispatch p σ d t)
  | .spec t a=>.spec (churchDispatch p σ d t) a
  | .num n=>numIR d n
  | .draw=>.draw
  | .recur n z s=>
    (.lam d N ((.lam (d+1) z.form ((.lam (d+2) (N⇒z.form⇒z.form) (loopIR z.form d)) @@
      churchDispatch p σ (d+2) s)) @@ churchDispatch p σ (d+1) z)) @@ churchDispatch p σ d n
  | .prim c x y=>
    (.lam d N ((.lam (d+1) N (dispatchIR p d c)) @@ churchDispatch p σ (d+1) y)) @@
      churchDispatch p σ d x
  | .port t=>.port (churchDispatch p σ d t)
  | .endMark=>.endMark

theorem churchDispatchForm (p : PR 3) (t : IR) (σ : Nat→Nat) (d : Nat) :
    (churchDispatch p σ d t).form=t.form := by
  induction t generalizing σ d with
  | var | draw | endMark=>rfl
  | num=>exact numIRForm _ _
  | lam i a t ih=>simp [churchDispatch,IR.form,ih]
  | app f x ihf ihx=>simp [churchDispatch,IR.form,ihf]
  | gen s t ih=>simp [churchDispatch,IR.form,ih]
  | spec t a ih=>simp [churchDispatch,IR.form,ih]
  | recur=>rfl
  | prim=>exact dispatchIRForm _ _ _
  | port=>rfl

theorem findNameMem {i j : Nat} {ns : List Nat} (h : findName i ns=some j) : i∈ns := by
  induction ns generalizing j with
  | nil=>simp [findName] at h
  | cons a as ih=>
    by_cases e : i=a
    · simp [e]
    · simp [findName,e] at h
      cases he : findName i as with
      | none => simp [he] at h
      | some k => exact List.mem_cons_of_mem _ (ih he)

def IRRenRel (ns : List Nat) (d : Nat) (σ τ : Nat→Nat) : Prop :=
  ∀ i j, findName i ns=some j → findName (σ i) (namesAt d)=some (τ j)

theorem IRRenRel.shift {ns : List Nat} {d : Nat} {σ τ : Nat→Nat}
    (h : IRRenRel ns d σ τ) : IRRenRel ns (d+1) σ (fun i=>τ i+1) := by
  intro i j hi
  have hj:=h i j hi
  have lt:=nameBelow (findNameMem hj)
  have ne : σ i≠d := by omega
  simp [namesAt,findName,ne,hj]

theorem IRRenRel.bind {ns : List Nat} {d i : Nat} {σ τ : Nat→Nat}
    (h : IRRenRel ns d σ τ) :
    IRRenRel (i::ns) (d+1) (renameBind σ i d) (PRSource.liftName τ) := by
  intro j k hj
  by_cases e : i=j
  · subst j
    simp [findName] at hj
    subst k
    simp [renameBind,namesAt,findName,PRSource.liftName]
  · have ne : j≠i:=Ne.symm e
    simp only [findName,ne,ite_false] at hj
    cases he : findName j ns with
    | none => simp [he] at hj
    | some l =>
      simp [he] at hj
      subst k
      have hs:=(h.shift) j l he
      simpa [renameBind,e,PRSource.liftName] using hs

theorem churchDispatchErase (p : PR 3) (t : IR) :
    ∀ ns d σ τ, IRRenRel ns d σ τ → ∀ u,
      t.erase ns=some u →
      eraseCBV (namesAt d) (churchDispatch p σ d t)=some (PRSource.elaborateAt p τ u) := by
  induction t with
  | var i a =>
    intro ns d σ τ h u hu
    cases he : findName i ns with
    | none => simp [IR.erase,he] at hu
    | some j =>
      simp [IR.erase,he] at hu
      subst u
      simp [churchDispatch,eraseCBV,h i j he,PRSource.elaborateAt]
  | lam i a t ih =>
    intro ns d σ τ h u hu
    cases he : t.erase (i::ns) with
    | none=>simp [IR.erase,he] at hu
    | some b=>
      simp [IR.erase,he] at hu
      subst u
      simp [churchDispatch,eraseCBV,PRSource.elaborateAt,← namesAtSucc,ih _ _ _ _ h.bind _ he]
  | app f x ihf ihx =>
    intro ns d σ τ h u hu
    cases hf : f.erase ns <;> cases hx : x.erase ns <;> simp [IR.erase,hf,hx] at hu
    subst u
    simp [churchDispatch,eraseCBV,PRSource.elaborateAt,ihf _ _ _ _ h _ hf,ihx _ _ _ _ h _ hx]
  | gen stored t ih =>
    intro ns d σ τ h u hu
    cases he:t.erase ns <;> simp [IR.erase,he] at hu
    subst u
    simp [churchDispatch,eraseCBV,PRSource.elaborateAt,ih _ _ _ _ h _ he]
  | spec t a ih =>
    intro ns d σ τ h u hu
    cases he:t.erase ns <;> simp [IR.erase,he] at hu
    subst u
    simp [churchDispatch,eraseCBV,PRSource.elaborateAt,ih _ _ _ _ h _ he]
  | num n =>
    intro ns d σ τ h u hu
    simp [IR.erase] at hu
    subst u
    exact numIRErase _ _
  | draw =>
    intro ns d σ τ h u hu
    simp [IR.erase] at hu
    subst u
    rfl
  | recur n z s ihn ihz ihs =>
    intro ns d σ τ h u hu
    cases hn : n.erase ns <;> cases hz:z.erase ns <;> cases hs:s.erase ns <;> simp [IR.erase,hn,hz,hs] at hu
    subst u
    have en:=ihn _ _ _ _ h _ hn
    have ez:=ihz _ _ _ _ h.shift _ hz
    have es:=ihs _ _ _ _ h.shift.shift _ hs
    simp [churchDispatch,eraseCBV,← namesAtSucc,loopIRErase,en,ez,es,PRSource.elaborateAt]
  | prim c x y ihx ihy =>
    intro ns d σ τ h u hu
    cases hx : x.erase ns <;> cases hy:y.erase ns <;> simp [IR.erase,hx,hy] at hu
    subst u
    have ex:=ihx _ _ _ _ h _ hx
    have ey:=ihy _ _ _ _ h.shift _ hy
    simp [churchDispatch,eraseCBV,← namesAtSucc,dispatchIRErase,ex,ey,PRSource.elaborateAt]
  | port | endMark => intro ns d σ τ h u hu; simp [IR.erase] at hu

def churchWithDispatcher (p : PR 3) (t : IR) : IR := churchDispatch p id 0 t

theorem churchWithDispatcherErase (p : PR 3) (t : IR) (u : Term)
    (h : t.erase []=some u) :
    eraseCBV [] (churchWithDispatcher p t)=some (PRSource.elaborate p u) :=
  churchDispatchErase p t [] 0 id id (by intro i j h; simp [findName] at h) u h

#print axioms churchDispatchForm
#print axioms churchDispatchErase
#print axioms churchWithDispatcherErase
end ParameterFreeReaders.PhysicalPlacement
