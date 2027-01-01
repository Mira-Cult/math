import OrdinalAnalysisAdaptersGroundReaderFunctional436.FunctionalDecisionAll
/-! Every literal bounded formula accepted by the original RCA0
syntactic guard has an elementary decision test, a success witness
and a uniform failure refuter for its raw functional matrix. This is
the atomization bridge, not an assumption about arbitrary matrices. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Ground.Elementary.Functional
open L2Logic L2Logic.L2
open Ground.Negative

def boundedDecision : (p : Form)→(Γ : List Ty)→Env Γ→RCA0.Bounded p→Decision Γ p
  | .eq t u,_,e,_=>atomicCode e (.eq t u)
  | .lt t u,_,e,_=>atomicCode e (.lt t u)
  | .mem t X,_,e,_=>atomicCode e (.mem t X)
  | .imp p q,Γ,e,h=>(boundedDecision p Γ e h.1).imp (boundedDecision q Γ e h.2)
  | .neg p,Γ,e,h=>(boundedDecision p Γ e h).neg
  | .all0 x q,Γ,e,h=>match q with
    | .imp a p=>match a with
      | .lt l t=>match l with
        | .var y=>
          let d:=boundedDecision (.imp (.lt (.var y) t) p) (.nat::Γ) (body0 e x) ⟨trivial,h.2⟩
          d.all0 x (term e t)
        | .zero | .succ _ | .add _ _ | .mul _ _=>False.elim h
      | .eq .. | .mem .. | .imp .. | .neg .. | .all0 .. | .all1 .. =>False.elim h
    | .eq .. | .lt .. | .mem .. | .neg .. | .all0 .. | .all1 .. =>False.elim h
  | .all1 _ _,_,_,h=>False.elim h

theorem boundedDecision_valid (p : Form) (Γ : List Ty) (e : Env Γ) (h : RCA0.Bounded p) :
    (boundedDecision p Γ e h).Valid e := by
  induction p generalizing Γ with
  | eq t u=>exact atomicCode_valid _ _ (.eq _ _)
  | lt t u=>exact atomicCode_valid _ _ (.lt _ _)
  | mem t X=>exact atomicCode_valid _ _ (.mem _ _)
  | imp p q ih jh=>exact Decision.imp_valid _ _ _ (ih _ _ h.1) (jh _ _ h.2)
  | neg p ih=>exact Decision.neg_valid _ _ (ih _ _ h)
  | all1 X p ih=>exact False.elim h
  | all0 x q ih=>
    cases q <;> try exact False.elim h
    case imp a p=>
      cases a <;> try exact False.elim h
      case lt l t=>
        cases l <;> try exact False.elim h
        case var y=>
          apply Decision.all0_valid
          · exact ih _ _ ⟨trivial,h.2⟩
          · intro f ρ n hn
            obtain ⟨same,fresh⟩:=h.1
            subst y
            change (((e.den f ρ).withNum x n).num x < t.eval ((e.den f ρ).withNum x n).num → truth ((e.den f ρ).withNum x n) p)
            have v : ((e.den f ρ).withNum x n).num x=n:=by simp [DEnvS.withNum]
            rw [v,termFresh _ _ _ _ fresh]
            intro lt
            rw [term_den] at hn
            exact False.elim (Nat.not_lt_of_ge hn lt)

#print axioms boundedDecision
#print axioms boundedDecision_valid
end Ground.Elementary.Functional
