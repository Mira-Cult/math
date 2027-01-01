import OrdinalAnalysisAdaptersSelectedArithmeticSource436.Legacy.Representation
import OrdinalAnalysisAdaptersSelectedArithmeticSource436.TowerSentence

/-! Actual original named well-order source theorem at every finite
hereditary tower, not a semantic replacement by another sentence. -/
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace OrdinalAnalysisAdaptersSelectedArithmeticSource436.Legacy
open L2Logic.L2 L2Logic.ACA0.Context L2Logic.Arithmetized L2Logic.Arithmetized.Relation
open PALogic.Spec.PA (Term)
open PALogic.PRRepresentation LogicCommon.Hilbert
open Aperture.Bridge hiding graph
open OrdinalAnalysisAdaptersSelectedArithmeticSource436.Stream
variable {T:Form→Prop}{Γ:List Form}
attribute [local irreducible] graph squareProgram towerComparator legacyRepAt
set_option pp.deepTerms false

def namedTotal : Form :=
  .all0 0 (.ex0 1 (.mem (squarePair (.var 0) (.var 1)) 1))
def namedUnique : Form :=
  .all0 0 (.all0 1 (.all0 2 (.imp
    (.and (.mem (squarePair (.var 0) (.var 1)) 1) (.mem (squarePair (.var 0) (.var 2)) 1))
    (.eq (.var 1) (.var 2)))))
def namedFailure (p:PR 2):Form :=
  .ex0 0 (.ex0 1 (.ex0 2 (.and (.mem (squarePair (.var 0) (.var 1)) 1)
    (.and (.mem (squarePair (.succ (.var 0)) (.var 2)) 1)
      (.neg (legacyRepAt 3 2 p (p2 (.var 2) (.var 1)) (.num 1)))))))
def namedWO (p:PR 2):Form:=.all1 1 (.imp (.and namedTotal namedUnique) (namedFailure p))

private theorem dneEqv(P:Form):Eqv T (.neg (.neg P)) P:=
  ⟨(under T []).dne P,(under T []).dni P⟩
private theorem renameExEqv {m:Nat}(r:Relation (m+1))(ts:Fin m→Term)(y:Nat)(hy:∀ i,y∉(ts i).vars):
    Eqv T ((Relation.ex r).compile ts) (.ex0 y (r.compile (Fin.cases (.var y) ts))):=
  (renameAllEqv (.neg r) ts y hy).neg

theorem totalNamedEqv : Eqv T (towerTotal squareProgram) namedTotal:=by
  let i:=Term.var 0
  let r:=Term.var 1
  let ts:Fin 1→Term:=Fin.cases i Fin.elim0
  have a:=renameAllEqv (T:=T) (.ex (totalBody 1 squareProgram)) Fin.elim0 0 (fun j=>Fin.elim0 j)
  have b:=renameExEqv (T:=T) (totalBody 1 squareProgram) ts 1 (fun j=>Fin.cases (by simp [ts,i,Term.vars]) (fun k=>Fin.elim0 k) j)
  have c:Eqv T ((totalBody 1 squareProgram).compile (p2 r i)) ((row 1 squareProgram).compile (p2 i r)):=
    Eqv.ofRules (fun _ d=>(totalRowRead 1 squareProgram i r).mp d) (fun _ d=>(totalRowRead 1 squareProgram i r).mpr d)
  exact a.trans ((b.trans ((c.trans (squareMemEqv 1 i r)).ex0 1)).all0 0)

private theorem predCheckEqv (p:PR 2)(ts:Fin 2→Term):
    Eqv T ((Relation.check p).compile ts) (graph p ts (.num 1)):=by unfold Relation.compile graph; exact Eqv.refl _
private theorem failureBodyEqv (A B C:Form): Eqv T (.neg (.and A (.and B (.neg C)))) (.imp A (.imp B C)):=by
  have e₁:=dneEqv (T:=T) (.imp A (.neg (.and B (.neg C))))
  have e₂:=dneEqv (T:=T) (.imp B (.neg (.neg C)))
  exact e₁.trans ((Eqv.refl A).imp (e₂.trans ((Eqv.refl B).imp (dneEqv C))))

private theorem oldDescendingEqv (p:PR 2):Eqv T ((desc 1 squareProgram p).compile Fin.elim0) (.neg (namedFailure p)):=by
  let i:=Term.var 0
  let r:=Term.var 1
  let z:=Term.var 2
  let ts:Fin 1→Term:=Fin.cases i Fin.elim0
  let us:Fin 2→Term:=Fin.cases r ts
  let vs:Fin 3→Term:=Fin.cases z us
  have a:=renameAllEqv (T:=T) (.all (.all (descentBody 1 squareProgram p))) Fin.elim0 0 (fun j=>Fin.elim0 j)
  have b:=renameAllEqv (T:=T) (.all (descentBody 1 squareProgram p)) ts 1 (fun j=>Fin.cases (by simp [ts,i,Term.vars]) (fun k=>Fin.elim0 k) j)
  have c:=renameAllEqv (T:=T) (descentBody 1 squareProgram p) us 2 (fun j=>Fin.cases (by simp [us,r,Term.vars]) (fun k=>Fin.cases (by change 2∉(Term.var 0).vars; simp [Term.vars]) (fun l=>Fin.elim0 l) k) j)
  have hOld:Eqv T ((oldRow 1 squareProgram).compile vs) ((Relation.mem 1 squareProgram).compile (p2 i r)):=
    Eqv.ofRules (fun _ d=>(stepOldRead squareProgram 1 i r z Fin.elim0).mp d) (fun _ d=>(stepOldRead squareProgram 1 i r z Fin.elim0).mpr d)
  have hNext:Eqv T ((nextRow 1 squareProgram).compile vs) ((Relation.mem 1 squareProgram).compile (p2 (.succ i) z)):=
    Eqv.ofRules (fun _ d=>(stepNextRead squareProgram 1 i r z Fin.elim0).mp d) (fun _ d=>(stepNextRead squareProgram 1 i r z Fin.elim0).mpr d)
  have cmpArgs:(fun k=>vs (p2 (0:Fin 3) 1 k))=p2 z r:=by
    funext k
    exact Fin.cases rfl (fun l=>Fin.cases rfl (fun q=>Fin.elim0 q) l) k
  have hCmp:Eqv T (((Relation.check p).project (p2 (0:Fin 3) 1)).compile vs) ((Relation.check p).compile (p2 z r)):=
    by
      apply Eqv.ofRules
      · intro Δ d
        have h:=(projectRead (T:=T) (Γ:=Δ) (.check p) (p2 (0:Fin 3) 1) vs).mp d
        rwa [cmpArgs] at h
      · intro Δ d
        apply (projectRead (.check p) (p2 (0:Fin 3) 1) vs).mpr
        rwa [cmpArgs]
  have rep:Eqv T (legacyRepAt 3 2 p (p2 z r) (.num 1)) (graph p (p2 z r) (.num 1)):=
    legacyBetaEqvAt p 3 2 (p2 z r) (.num 1) (by
      intro k
      refine Fin.cases ?_ (fun l=>Fin.cases ?_ (fun z=>Fin.elim0 z) l) k
      · intro v h;have e:v=2:=by simpa [p2,z,Term.vars] using h
        omega
      · intro v h;change v∈(Term.var 1).vars at h;have e:v=1:=by simpa [Term.vars] using h
        omega)
      (by simp [PALogic.Spec.PA.Term.num,Term.vars])
  let A:=Form.mem (squarePair i r) 1
  let B:=Form.mem (squarePair (.succ i) z) 1
  let C:=legacyRepAt 3 2 p (p2 z r) (.num 1)
  let F:=Form.and A (.and B (.neg C))
  have body:Eqv T ((descentBody 1 squareProgram p).compile vs) (.imp A (.imp B C)):=
    (hOld.trans (squareMemEqv 1 i r)).imp ((hNext.trans (squareMemEqv 1 (.succ i) z)).imp
      (hCmp.trans ((predCheckEqv p (p2 z r)).trans rep.symm)))
  have body':Eqv T ((descentBody 1 squareProgram p).compile vs) (.neg F):=
    body.trans (failureBodyEqv A B C).symm
  have stack:=a.trans ((b.trans ((c.trans (body'.all0 2)).all0 1)).all0 0)
  have e2:Eqv T (.neg (.ex0 2 F)) (.all0 2 (.neg F)):=dneEqv _
  have e1:Eqv T (.neg (.ex0 1 (.ex0 2 F))) (.all0 1 (.all0 2 (.neg F))):=
    (dneEqv _).trans (e2.all0 1)
  have e0:Eqv T (.neg (.ex0 0 (.ex0 1 (.ex0 2 F)))) (.all0 0 (.all0 1 (.all0 2 (.neg F)))):=
    (dneEqv _).trans (e1.all0 0)
  exact stack.trans e0.symm

theorem namedWODerives (j:Nat):L2Logic.ACA0.Derives T (namedWO (towerComparator j)):=by
  let p:=towerComparator j
  change D T [] (namedWO p)
  unfold namedWO
  apply gen1
  · apply introImp
    let A:=Form.and namedTotal namedUnique
    let F:=namedFailure p
    let H:=under T [A]
    have ha:D T [A] (Form.and namedTotal namedUnique):=hyp (by simp [A])
    have total:D T [A] (towerTotal squareProgram):=
      totalNamedEqv.mpr (H.mp (H.and_left namedTotal namedUnique) ha)
    have descent:D T [A] (.imp (towerDesc squareProgram j) Form.bot):=by
      have d0:D T [] (.all1 1 (.imp (towerTotal squareProgram) (.imp (towerDesc squareProgram j) Form.bot))):=noDescendingDerives squareProgram j
      have d1:D T [A] (.all1 1 (.imp (towerTotal squareProgram) (.imp (towerDesc squareProgram j) Form.bot))):=weaken d0 (by simp)
      exact mp (all1Self d1) total
    apply H.mp (H.clavius F)
    apply introImp
    let Δ:=[A]++[.neg F]
    let K:=under T Δ
    have nf:D T Δ (.neg F):=hyp (by simp [Δ])
    have d:D T Δ (towerDesc squareProgram j):=(oldDescendingEqv p).mpr nf
    have bad:D T Δ Form.bot:=mp (weaken descent (fun f hf=>List.mem_append_left _ hf)) d
    exact K.mp (K.mp (K.ex_falso (.eq .zero .zero) F) bad) (eqRefl _)
  · intro f hf;contradiction

#print axioms namedWODerives
end OrdinalAnalysisAdaptersSelectedArithmeticSource436.Legacy
