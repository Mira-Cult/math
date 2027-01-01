import L2Logic.RelationProject
import L2Logic.RelationCompValues

/-! Capture-safe substitution of arbitrary primitive-recursive numerical
arguments throughout an arithmetical relation. Proof transport is in the
original ACA0 calculus, including quantified formulas. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.Arithmetized.Relation
open L2Logic.L2 L2Logic.ACA0.Context PALogic.Spec.PA PALogic.PRRepresentation
open Aperture.Bridge
variable {T:L2Logic.L2.Form→Prop}{Γ:List L2Logic.L2.Form}

def liftPRInputs {k n:Nat}(gs:Fin k→PR n):Fin (k+1)→PR (n+1):=
  Fin.cases (.proj 0) (fun i=>projectPR (gs i) Fin.succ)

def mapPRInputs : {k n:Nat}→Relation k→(Fin k→PR n)→Relation n
  | _,_,.check p,gs=>.check (composeInputs p gs)
  | _,_,.mem X p,gs=>.mem X (composeInputs p gs)
  | _,_,.imp p q,gs=>.imp (mapPRInputs p gs) (mapPRInputs q gs)
  | _,_,.neg p,gs=>.neg (mapPRInputs p gs)
  | _,_,.all p,gs=>.all (mapPRInputs p (liftPRInputs gs))

theorem liftedPRValue {k n:Nat}(gs:Fin k→PR n)(ts:Fin n→Term)(us:Fin k→Term)(v:Term)
    (ds:∀ i,D T Γ (graph (gs i) ts (us i))):
    ∀ i,D T Γ (graph (liftPRInputs gs i) (Fin.cases v ts) (Fin.cases v us i)):=by
  intro i
  refine Fin.cases (eqRefl v) (fun j=>?_) i
  simp only [liftPRInputs, Fin.cases_succ]
  have ht := projectGraphRead (T := T) (Γ := Γ) (gs j) Fin.succ (Fin.cases v ts) (us j)
  simp only [Fin.cases_succ] at ht
  exact ht.mpr (ds j)

theorem mapPRRead {k n:Nat}(r:Relation k)(gs:Fin k→PR n)(ts:Fin n→Term)(us:Fin k→Term)
    (ds:∀ i,D T Γ (graph (gs i) ts (us i))):
    D T Γ ((r.mapPRInputs gs).compile ts) ↔ D T Γ (r.compile us):=by
  induction r generalizing n Γ with
  | check p=>
    exact graphComposeInputs p gs ts us (.num 1) ds
  | mem X p=>
    exact memComposeInputs p gs ts us X ds
  | imp p q ih jh=>
    constructor
    · intro d
      apply introImp
      let Δ:=Γ++[p.compile us]
      have ext:∀ f∈Γ,f∈Δ:=fun f h=>List.mem_append_left _ h
      have a:D T Δ (p.compile us):=hyp (by simp [Δ])
      exact (jh (Γ:=Δ) gs ts us (fun i=>weaken (ds i) ext)).mp
        (mp (weaken d ext) ((ih (Γ:=Δ) gs ts us (fun i=>weaken (ds i) ext)).mpr a))
    · intro d
      apply introImp
      let Δ:=Γ++[(p.mapPRInputs gs).compile ts]
      have ext:∀ f∈Γ,f∈Δ:=fun f h=>List.mem_append_left _ h
      have a:D T Δ ((p.mapPRInputs gs).compile ts):=hyp (by simp [Δ])
      exact (jh (Γ:=Δ) gs ts us (fun i=>weaken (ds i) ext)).mpr
        (mp (weaken d ext) ((ih (Γ:=Δ) gs ts us (fun i=>weaken (ds i) ext)).mp a))
  | neg p ih=>
    constructor
    · intro d
      let P:=p.compile us
      let Δ:=Γ++[P]
      have a:D T Δ P:=hyp (by simp [Δ])
      exact mp ((under T Γ).contrapos (introImp ((ih (Γ:=Δ) gs ts us
        (fun i=>weaken (ds i) (fun f h=>List.mem_append_left _ h))).mpr a))) d
    · intro d
      let P:=(p.mapPRInputs gs).compile ts
      let Δ:=Γ++[P]
      have a:D T Δ P:=hyp (by simp [Δ])
      exact mp ((under T Γ).contrapos (introImp ((ih (Γ:=Δ) gs ts us
        (fun i=>weaken (ds i) (fun f h=>List.mem_append_left _ h))).mp a))) d
  | all p ih=>
    constructor
    · intro d
      apply allCompileIntroFresh _ _ ((List.ofFn ts).flatMap Term.vars)
      intro y _ _ _
      have h:=allCompileElim _ _ (.var y) d
      exact (ih (liftPRInputs gs) (Fin.cases (.var y) ts) (Fin.cases (.var y) us)
        (liftedPRValue gs ts us (.var y) ds)).mp h
    · intro d
      apply allCompileIntroFresh _ _ ((List.ofFn us).flatMap Term.vars)
      intro y _ _ _
      have h:=allCompileElim _ _ (.var y) d
      exact (ih (liftPRInputs gs) (Fin.cases (.var y) ts) (Fin.cases (.var y) us)
        (liftedPRValue gs ts us (.var y) ds)).mpr h

#print axioms mapPRRead
end L2Logic.Arithmetized.Relation
