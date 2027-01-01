import OrdinalAnalysisAdaptersSelectedArithmeticSource436.StreamBase
import L2Logic.RelationOrdinaryInduction
import PRAL2Bridge.PRGraphValueCheck
import L2Logic.PRGraphSuccessor

/-! Source arithmetic induction for closure of an actual paired set
under primitive recursion. No standard-model truth is used. -/
set_option autoImplicit false
set_option maxHeartbeats 300000
namespace OrdinalAnalysisAdaptersSelectedArithmeticSource436.Legacy
open L2Logic.L2 L2Logic.ACA0.Context L2Logic.Arithmetized L2Logic.Arithmetized.Relation
open PALogic.Spec.PA (Term)
open PALogic.PRRepresentation Aperture.Bridge LogicCommon.Hilbert
open OrdinalAnalysisAdaptersSelectedArithmeticSource436.Stream (p2)
variable {T:Form→Prop}{Γ:List Form}
attribute [local irreducible] graph graphValueCheck
set_option pp.deepTerms false

private theorem checkGraphEq {k:Nat}(p:PR k)(ts:Fin k→Term) : (Relation.check p).compile ts=graph p ts (.num 1):=by
  unfold Relation.compile graph
  rfl

def recRow (q:PR 2)(X:Nat)(m:Nat):Relation (m+2):=
  (Relation.mem X q).project (p2 1 0)

def recInvariant (q:PR 2)(X:Nat){m:Nat}(b:PR m)(s:PR (m+2)):Relation (m+1):=
  .all (.imp (.check (graphValueCheck (.recN b s))) (recRow q X m))

theorem recRowRead (q:PR 2)(X:Nat){m:Nat}(i r:Term)(ts:Fin m→Term):
    D T Γ ((recRow q X m).compile (Fin.cases r (Fin.cases i ts)))↔
    D T Γ ((Relation.mem X q).compile (p2 i r)):=by
  have h:=projectRead (T:=T) (Γ:=Γ) (.mem X q) (p2 (1:Fin (m+2)) 0) (Fin.cases r (Fin.cases i ts))
  have e:(fun k=>Fin.cases r (Fin.cases i ts) (p2 (1:Fin (m+2)) 0 k))=p2 i r:=by
    funext k
    refine Fin.cases rfl (fun k=>Fin.cases rfl (fun z=>Fin.elim0 z) k) k
  rw [e] at h
  exact h

private theorem rowFromInvariant (q:PR 2)(X:Nat){m:Nat}(b:PR m)(s:PR (m+2))
    (ts:Fin m→Term)(i r:Term)
    (inv:D T Γ ((recInvariant q X b s).compile (Fin.cases i ts)))
    (g:D T Γ (graph (.recN b s) (Fin.cases i ts) r)):
    D T Γ ((Relation.mem X q).compile (p2 i r)):=by
  have h:=allCompileElim (.imp (.check (graphValueCheck (.recN b s))) (recRow q X m)) (Fin.cases i ts) r inv
  have hg := (graphValueCheckRead (T:=T) (Γ:=Γ) (.recN b s) (Fin.cases i ts) r).mp g
  change D T Γ (.imp ((Relation.check (graphValueCheck (.recN b s))).compile (Fin.cases r (Fin.cases i ts))) _) at h
  rw [checkGraphEq] at h
  exact (recRowRead q X i r ts).mp (mp h hg)

theorem recSetClosure (q:PR 2)(X:Nat){m:Nat}(b:PR m)(s:PR (m+2))(ts:Fin m→Term)
    (base:∀ Δ,(∀ f∈Γ,f∈Δ)→∀ r,D T Δ (graph b ts r)→
      D T Δ ((Relation.mem X q).compile (p2 .zero r)))
    (step:∀ Δ,(∀ f∈Γ,f∈Δ)→∀ i r z,
      D T Δ ((Relation.mem X q).compile (p2 i r))→D T Δ (graph s (Fin.cases r (Fin.cases i ts)) z)→
      D T Δ ((Relation.mem X q).compile (p2 (.succ i) z))):
    D T Γ ((Relation.all (recInvariant q X b s)).compile ts):=by
  apply compileInduction (recInvariant q X b s) ts
  · unfold recInvariant
    apply allCompileIntroFresh _ _ []
    intro r _ _ _
    apply introImp
    let A:=Relation.check (graphValueCheck (.recN b s))
    let args:Fin (m+2)→Term:=Fin.cases (.var r) (Fin.cases .zero ts)
    let Δ:=Γ++[A.compile args]
    have g:D T Δ (graph (.recN b s) (Fin.cases .zero ts) (.var r)):=
      (graphValueCheckRead (.recN b s) (Fin.cases .zero ts) (.var r)).mpr (by rw [←checkGraphEq]; change D T Δ (A.compile args); exact hyp (by simp [Δ]))
    exact (recRowRead q X .zero (.var r) ts).mpr (base Δ (fun f hf=>List.mem_append_left _ hf) _ (graphRecZeroForward b s ts _ g))
  · intro i _ _
    let P:=(recInvariant q X b s).compile (Fin.cases (.var i) ts)
    let Δ:=Γ++[P]
    change D T Δ ((recInvariant q X b s).compile (Fin.cases (.succ (.var i)) ts))
    unfold recInvariant
    apply allCompileIntroFresh _ _ []
    intro z _ _ _
    apply introImp
    let A:=Relation.check (graphValueCheck (.recN b s))
    let args:Fin (m+2)→Term:=Fin.cases (.var z) (Fin.cases (.succ (.var i)) ts)
    let Θ:=Δ++[A.compile args]
    have g:D T Θ (graph (.recN b s) (Fin.cases (.succ (.var i)) ts) (.var z)):=
      (graphValueCheckRead (.recN b s) (Fin.cases (.succ (.var i)) ts) (.var z)).mpr (by rw [←checkGraphEq]; change D T Θ (A.compile args); exact hyp (by simp [Θ]))
    apply withRecSucc b s ts (.var i) (.var z) g _ []
    intro Λ r _ ext old next
    apply (recRowRead q X (.succ (.var i)) (.var z) ts).mpr
    apply step Λ (fun f hf=>ext _ (List.mem_append_left _ (List.mem_append_left _ hf))) (.var i) (.var r) (.var z) _ next
    apply rowFromInvariant q X b s ts (.var i) (.var r) _ old
    have hp:P∈Δ:=by simp [Δ]
    exact hyp (ext _ (List.mem_append_left _ hp))

#print axioms recSetClosure
end OrdinalAnalysisAdaptersSelectedArithmeticSource436.Legacy
