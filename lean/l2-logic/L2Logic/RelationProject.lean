import L2Logic.PRProjectionRelations
import L2Logic.RelationFreshQuantifier

/-! Capture-safe argument reindexing of the entire arithmetical relation
language, with literal proof transport, not only standard semantics. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.Arithmetized.Relation
open L2Logic.L2 L2Logic.ACA0.Context PALogic.Spec.PA PALogic.PRRepresentation
open Aperture.Bridge
variable {T:L2Logic.L2.Form→Prop}{Γ:List L2Logic.L2.Form}

def liftIndices {k n:Nat}(idx:Fin k→Fin n):Fin (k+1)→Fin (n+1):=
  Fin.cases 0 (fun i=>(idx i).succ)

def project : {k n:Nat}→Relation k→(Fin k→Fin n)→Relation n
  | _,_,.check p,idx=>.check (projectPR p idx)
  | _,_,.mem X p,idx=>.mem X (composeInputs p (fun i=>.proj (idx i)))
  | _,_,.imp p q,idx=>.imp (project p idx) (project q idx)
  | _,_,.neg p,idx=>.neg (project p idx)
  | _,_,.all p,idx=>.all (project p (liftIndices idx))

theorem liftIndicesTerms {k n:Nat}(idx:Fin k→Fin n)(ts:Fin n→Term)(a:Term):
    (fun i=>Fin.cases a ts (liftIndices idx i))=Fin.cases a (fun j=>ts (idx j)):=by
  funext i
  exact Fin.cases rfl (fun j=>rfl) i

theorem projectRead {k n:Nat}(r:Relation k)(idx:Fin k→Fin n)(ts:Fin n→Term):
    D T Γ ((r.project idx).compile ts) ↔ D T Γ (r.compile (fun i=>ts (idx i))):=by
  induction r generalizing n Γ with
  | check p=>exact projectCheckRead p idx ts
  | mem X p=>
    -- membership projection uses the optimized composition implementation
    exact memComposeInputs p (fun i=>.proj (idx i)) ts (fun i=>ts (idx i)) X (fun i=>eqRefl _)
  | imp p q ih jh=>
    constructor
    · intro d
      apply introImp
      let Δ:=Γ++[p.compile (fun i=>ts (idx i))]
      have ext:∀ f∈Γ,f∈Δ:=fun f h=>List.mem_append_left _ h
      have a:D T Δ (p.compile (fun i=>ts (idx i))):=hyp (by simp [Δ])
      exact (jh (Γ:=Δ) idx ts).mp (mp (weaken d ext) ((ih (Γ:=Δ) idx ts).mpr a))
    · intro d
      apply introImp
      let Δ:=Γ++[(p.project idx).compile ts]
      have ext:∀ f∈Γ,f∈Δ:=fun f h=>List.mem_append_left _ h
      have a:D T Δ ((p.project idx).compile ts):=hyp (by simp [Δ])
      exact (jh (Γ:=Δ) idx ts).mpr (mp (weaken d ext) ((ih (Γ:=Δ) idx ts).mp a))
  | neg p ih=>
    constructor
    · intro d
      let P:=p.compile (fun i=>ts (idx i))
      let Δ:=Γ++[P]
      have a:D T Δ P:=hyp (by simp [Δ])
      exact mp ((under T Γ).contrapos (introImp ((ih (Γ:=Δ) idx ts).mpr a))) d
    · intro d
      let P:=(p.project idx).compile ts
      let Δ:=Γ++[P]
      have a:D T Δ P:=hyp (by simp [Δ])
      exact mp ((under T Γ).contrapos (introImp ((ih (Γ:=Δ) idx ts).mp a))) d
  | all p ih=>
    constructor
    · intro d
      apply allCompileIntroFresh _ _ []
      intro y _ _ _
      have h:=allCompileElim _ _ (.var y) d
      have q:=(ih (Γ:=Γ) (liftIndices idx) (Fin.cases (.var y) ts)).mp h
      rwa [liftIndicesTerms] at q
    · intro d
      apply allCompileIntroFresh _ _ []
      intro y _ _ _
      have h:=allCompileElim _ _ (.var y) d
      apply (ih (Γ:=Γ) (liftIndices idx) (Fin.cases (.var y) ts)).mpr
      rwa [liftIndicesTerms]

#print axioms projectRead
end L2Logic.Arithmetized.Relation
