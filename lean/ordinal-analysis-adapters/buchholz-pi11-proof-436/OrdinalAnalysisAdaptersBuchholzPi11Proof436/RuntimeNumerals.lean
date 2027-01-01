import OrdinalAnalysisAdaptersBuchholzPi11Proof436.DirectRuntimeModel
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed Aperture.PRA.ParameterFreePathModel
variable {M : Type} [Ops M] [Model M]
theorem numeralEvalM {n : Nat} (p : PR n) (xs : Fin n→Nat) :
    eval p (fun i=>modelNumeral (xs i))=(modelNumeral (p.eval xs):M) := by
  induction p with
  | zero=>exact Equations.zero _
  | succ=>
    change eval PR.succ _ = S (modelNumeral (xs 0))
    unfold S at1
    congr 1
    funext i; exact Fin.cases rfl (fun j=>Fin.elim0 j) i
  | proj i=>exact Equations.proj i _
  | comp p f ih jh=>
    rw [Equations.comp]
    have e : (fun i=>eval (f i) (fun j=>modelNumeral (xs j)))=
      (fun i=>modelNumeral ((f i).eval xs)) := funext (fun i=>jh i xs)
    rw [e,ih]
    rfl
  | @recN m b s ihb ihs=>
    let tail := fun (i : Fin m)=>xs i.succ
    have h : ∀ k : Nat,eval (PR.recN b s) (push (modelNumeral (M:=M) k) (fun i=>modelNumeral (tail i)))=
        modelNumeral ((PR.recN b s).eval (Aperture.Bridge.cons k tail)) := by
      intro k
      induction k with
      | zero=>rw [modelNumeral,Equations.recZ,ihb];rfl
      | succ k ih=>
        rw [modelNumeral,Equations.recS,ih]
        have e : push (modelNumeral ((PR.recN b s).eval (Aperture.Bridge.cons k tail)))
          (push (modelNumeral (M:=M) k) (fun i=>modelNumeral (tail i))) =
            (fun i=>modelNumeral ((Aperture.Bridge.cons ((PR.recN b s).eval (Aperture.Bridge.cons k tail))
              (Aperture.Bridge.cons k tail)) i)) := by
          funext i
          refine Fin.cases rfl (fun j=>Fin.cases rfl (fun _=>rfl) j) i
        rw [e,ihs]
        rfl
    have e1 : (fun i=>modelNumeral (M:=M) (xs i)) =
        push (modelNumeral (xs 0)) (fun i=>modelNumeral (tail i)) := by
      funext i; exact Fin.cases rfl (fun _=>rfl) i
    rw [e1,h]
    congr 1

theorem numeralTermM (ν : Nat→M) (k : Nat) :
    (praNTerm (.num k)).val ν=modelNumeral k := by
  induction k with
  | zero=>exact modelNTermZero ν
  | succ k ih=>exact (modelNTermSucc ν (.num k)).trans (congrArg S ih)

theorem numeralConsM (a b : Nat) :
    (modelNumeral (Aperture.Batch.encode a b+1):M)=consN (modelNumeral a) (modelNumeral b) := by
  let p : PR 2 := inc (pair (.proj 0) (.proj 1))
  let xs : Fin 2→Nat := Aperture.Bridge.cons a (Aperture.Bridge.cons b Fin.elim0)
  have h := numeralEvalM (M:=M) p xs
  unfold p at h
  rw [incE,pairE,Equations.proj,Equations.proj] at h
  rw [runInc,runPair] at h
  exact h.symm

theorem numeralPackM (xs : List Nat) :
    (modelNumeral (Aperture.KB.pack xs):M)=packM (xs.map modelNumeral) := by
  induction xs with
  | nil=>rfl
  | cons a xs ih=>
    change modelNumeral (Aperture.Batch.encode a (Aperture.KB.pack xs)+1)=consN (modelNumeral a) (packM (xs.map modelNumeral))
    rw [numeralConsM,ih]

#print axioms numeralEvalM
#print axioms numeralPackM
end ParameterFreeReaders.Buchholz.ID.Candidates
