import OrdinalAnalysisAdaptersACA0WOP436.OmegaBadRangeImpossible
import L2Logic.ArithSetRename
import L2Logic.RelationFiberScope

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 500000
namespace L2Logic.OmegaExponent
open L2Logic.L2 L2Logic.ACA0.Context L2Logic.CodedOmega L2Logic.Arithmetized L2Logic.Arithmetized.Relation L2Logic.Arithmetized.Trajectory
open PALogic.Spec.PA PALogic.PAControls PALogic.PRRepresentation Aperture.Bridge
variable {T:L2Logic.L2.Form→Prop}{Γ:List L2.Form}

theorem safeTermOfNoBind (x:Nat)(t:Term)(p:L2.Form)(h:∀ v∈t.vars,v∉boundNums p):SafeSubst0 x t p:=by
  induction p with
  | eq _ _=>trivial
  | lt _ _=>trivial
  | mem _ _=>trivial
  | imp p q ih jh=>exact ⟨ih (fun v hv hm=>h v hv (List.mem_append_left _ hm)),jh (fun v hv hm=>h v hv (List.mem_append_right _ hm))⟩
  | neg p ih=>exact ih h
  | all1 _ p ih=>exact ih h
  | all0 y p ih=>exact .inr ⟨fun hv=>h y hv (by simp [boundNums]),ih (fun v hv hm=>h v hv (by simp [boundNums,hm]))⟩

theorem arithSetFresh (p:L2.Form)(h:IsArith p)(X Y:Nat)(fr:X∉p.freeSetVars):p.subst1 X Y=p:=by
  induction p with
  | eq _ _=>rfl
  | lt _ _=>rfl
  | mem t Z=>have ne:Z≠X:=by simpa [L2.Form.freeSetVars,eq_comm] using fr
             simp [L2.Form.subst1,ne]
  | imp p q ih jh=>simp only [L2.Form.freeSetVars,List.mem_append,not_or] at fr
                   simp [L2.Form.subst1,ih h.1 fr.1,jh h.2 fr.2]
  | neg p ih=>simp [L2.Form.subst1,ih h fr]
  | all0 x p ih=>simp [L2.Form.subst1,ih h fr]
  | all1 _ _ _=>exact False.elim h

def rawG (X i u:Nat):L2.Form:=graphMember X 3 (.var i) (.var u)
def rawNext (X:Nat):L2.Form:=graphMember X 3 (.succ (.var 0)) (.var 2)
def rawTotal (X:Nat):L2.Form:=.all0 0 (.ex0 1 (rawG X 0 1))
def rawSingle (X:Nat):L2.Form:=.all0 0 (.all0 1 (.all0 2 (.imp (rawG X 0 1) (.imp (rawG X 0 2) (.eq (.var 1) (.var 2))))))
def rawLegal (X:Nat):L2.Form:=.all0 0 (.all0 1 (.imp (rawG X 0 1) powDom))
def rawDesc (X:Nat):L2.Form:=.all0 0 (.all0 1 (.all0 2 (.imp (rawG X 0 1) (.imp (rawNext X) powLess))))
def rawBad (X:Nat):L2.Form:=.and (rawTotal X) (.and (rawSingle X) (.and (rawLegal X) (rawDesc X)))

theorem powerSets : 4∉powDom.freeSetVars ∧ 4∉powLess.freeSetVars := by
  unfold powDom powLess;rw [compileSetNames,compileSetNames]
  decide

theorem rawBadSubst : (rawBad 4).subst1 4 0=badGraph powDom powLess := by
  have p:=arithSetFresh powDom componentArithmetic.2.2.1 4 0 powerSets.1
  have q:=arithSetFresh powLess componentArithmetic.2.2.2.1 4 0 powerSets.2
  simp [rawBad,rawTotal,rawSingle,rawLegal,rawDesc,rawG,rawNext,badGraph,totalGraph,singleGraph,legalGraph,descendingGraph,g,gNext,
    graphMember,pairFormula,L2.Form.subst1,L2.Form.ex0,L2.Form.and,p,q]

theorem rawTotalAt (X:Nat)(i:Term)
    (h:D T Γ (rawTotal X))(fr1:1∉i.vars)(fr3:3∉i.vars):
    D T Γ (.ex0 1 (graphMember X 3 i (.var 1))) := by
  unfold rawTotal at h
  have safe:SafeSubst0 0 i (.ex0 1 (rawG X 0 1)):=by
    apply safeTermOfNoBind
    intro v hv
    simpa [rawG,graphMember,pairFormula,L2.Form.ex0,L2.Form.and,boundNums] using
      (show v≠1 ∧ v≠3 from ⟨fun e=>fr1 (e ▸ hv),fun e=>fr3 (e ▸ hv)⟩)
  have d:=all0Elim h i safe
  simpa [rawG,graphMember,pairFormula,L2.Form.ex0,L2.Form.and,L2.Form.subst0,Term.subst] using d

theorem rawTotalRead (X:Nat)(i:Term)(h:D T Γ (rawTotal X))(fr1:1∉i.vars)(fr3:3∉i.vars):
    D T Γ ((Relation.ex (graphRowAt X)).compile (fun _=>i)) := by
  let P:=graphMember X 3 i (.var 1)
  have d:=rawTotalAt X i h fr1 fr3
  change D T Γ (.ex0 1 P) at d
  apply withExistsFreshShadow d [3]
  intro v _ fresh _ _
  let Δ:=Γ++[P.subst0 1 (.var v)]
  have nv:3∉(Term.var v).vars:=by
    intro h;have e:3=v:=by simpa [Term.vars] using h
    exact fresh (by simp [←e])
  have e:P.subst0 1 (.var v)=graphMember X 3 i (.var v):=by
    simp [P,graphMember,pairFormula,L2.Form.ex0,L2.Form.and,L2.Form.subst0,Term.subst,term_subst_of_not_mem i 1 (.var v) fr1]
  have p:D T Δ (graphMember X 3 i (.var v)):=e ▸ hyp (by simp [Δ])
  have r:=(codedGraphRead X 3 i (.var v) fr3 nv).mp p
  apply existsCompileIntro (graphRowAt X) (fun _=>i) (.var v)
  have eq:(Fin.cases (.var v) (fun _=>i):Fin 2→Term)=v2 (.var v) i:=by
    funext j;exact Fin.cases rfl (fun k=>Fin.cases rfl (fun z=>Fin.elim0 z) k) j
  rw [eq]
  exact (rowAtRead X i (.var v)).mpr r

#print axioms rawBadSubst
#print axioms rawTotalRead
end L2Logic.OmegaExponent
