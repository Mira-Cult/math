import OrdinalAnalysisAdaptersGroundReaderFunctional436.FunctionalInductionWitnessExact
set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace Ground.Elementary.Functional
open L2Logic.L2

theorem indWitnessValid {Γ p} (d : SigmaBridge (.nat::Γ) p) (e : Env Γ) (x : Nat)
    (h : d.Valid (body0 e x)) (f : Nat→Nat) (ρ : DEnv Γ)
    (z : Values (indFullShape p).counter) :
    indMatrix (p:=p) (e.den f ρ) x ((indWitness d).den f ρ) z := by
  let W:=(shape p).witness
  let bc:=Values.split W z
  let b:=bc.1
  let yz:=Values.split (indStepShape p).witness bc.2
  let s:=yz.1
  let n:=headVal yz.2
  let c:=tailVal yz.2
  have ez : yz.2=Values.cons (A:=.nat) n c:=by
    change yz.2=Values.cons (headVal yz.2) (tailVal yz.2)
    generalize yz.2=yy
    cases yy
    rfl
  have ebc : bc.2=s.append (.cons n c):=by
    have hh:=Values.append_split (indStepShape p).witness bc.2
    change s.append yz.2=bc.2 at hh
    rw [ez] at hh
    exact hh.symm
  have ez' : z=b.append (s.append (.cons n c)):=by
    have hh:=Values.append_split W z
    change b.append bc.2=z at hh
    rw [ebc] at hh
    exact hh.symm
  rw [ez']
  unfold indMatrix
  refine (stepImpMatrix (a:=shape p) (b:=indInnerShape p)
    (holds ((e.den f ρ).withNum x 0) p)
    (impMatrix (forallMatrix .nat (fun i=>impMatrix (holds ((e.den f ρ).withNum x i) p)
      (holds ((e.den f ρ).withNum x (i+1)) p)))
      (forallMatrix .nat (fun i=>holds ((e.den f ρ).withNum x i) p)))
    ((indWitness d).den f ρ) b (s.append (.cons n c))).mpr ?_
  unfold indWitness
  erw [Pack.den_append,Values.split_append,outerGExact]
  intro base
  let r : Ren Γ (bindCtx W Γ):=liftRen W Γ
  let δ : DEnv (bindCtx W Γ):=bindEnv W ρ b
  let d':=d.rename r.under
  let b':=Pack.args W Γ
  unfold indOuterF
  erw [Pack.abstract_den]
  change impMatrix _ _ ((indInnerOut d' b').den f δ) (s.append (.cons n c))
  refine (stepImpMatrix (a:=indStepShape p) (b:=indGoalShape p)
    (forallMatrix .nat (fun i=>impMatrix (holds ((e.den f ρ).withNum x i) p)
      (holds ((e.den f ρ).withNum x (i+1)) p)))
    (forallMatrix .nat (fun i=>holds ((e.den f ρ).withNum x i) p))
    ((indInnerOut d' b').den f δ) s (.cons n c)).mpr ?_
  unfold indInnerOut
  erw [Pack.den_append,Values.split_append,innerGExact]
  have eb : b'.den f δ=b:=Pack.args_den W Γ f ρ b
  erw [eb,stepRequestRename d r f ρ δ (fun {_} i=>liftRen_den W Γ ρ b i)]
  intro step
  change holds ((e.den f ρ).withNum x n) p
    (Values.call [.nat] (shape p).witness
      (Values.call (indStepShape p).witness (indGoalShape p).witness ((indInnerF d' b').den f δ) s)
      (.cons n .nil)) c
  erw [innerFExact,eb,courseRename d r f ρ δ (fun {_} i=>liftRen_den W Γ ρ b i)]
  unfold d' SigmaBridge.synthValue
  rw [(d.rename_exact r.under f (extendD ρ n) (extendD δ n)
    (by intro A i; cases i with | here=>rfl | there i=>exact liftRen_den W Γ ρ b i)).2.2.2]
  exact courseCorrect d e x h f ρ b s n c base step

#print axioms indWitnessValid
end Ground.Elementary.Functional
