import OrdinalAnalysisAdaptersGroundReaderFunctional436.FunctionalInductionWitness
set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace Ground.Elementary.Functional
open L2Logic.L2

theorem innerFExact {Γ p} (d : SigmaBridge (.nat::Γ) p) (b : Pack Γ (shape p).witness)
    (f : Nat→Nat) (ρ : DEnv Γ) (s : Values (indStepShape p).witness) (n : Nat) :
    Values.call [.nat] (shape p).witness
      (Values.call (indStepShape p).witness (indGoalShape p).witness ((indInnerF d b).den f ρ) s)
      (.cons n .nil) =
      d.synthValue f (extendD ρ n) (course d s (b.den f ρ) f ρ n) := by
  let W:=(indStepShape p).witness
  let r : Ren Γ (bindCtx W Γ):=liftRen W Γ
  let δ : DEnv (bindCtx W Γ):=bindEnv W ρ s
  unfold indInnerF
  erw [Pack.abstract_den,goalOutExact,Pack.args_den]
  have eb : (b.rename r).den f δ=b.den f ρ:=Pack.rename_den r b f ρ δ (fun {_} i=>liftRen_den W Γ ρ s i)
  change (d.rename r.under).synthValue f (extendD δ n)
    (course (d.rename r.under) s ((b.rename r).den f δ) f δ n)=_
  rw [eb,courseRename d r f ρ δ (fun {_} i=>liftRen_den W Γ ρ s i)]
  unfold SigmaBridge.synthValue
  rw [(d.rename_exact r.under f (extendD ρ n) (extendD δ n)
    (by intro A i; cases i with | here=>rfl | there i=>exact liftRen_den W Γ ρ s i)).2.2.2]

theorem innerGExact {Γ p} (d : SigmaBridge (.nat::Γ) p) (b : Pack Γ (shape p).witness)
    (f : Nat→Nat) (ρ : DEnv Γ) (s : Values (indStepShape p).witness)
    (n : Nat) (c : Values (shape p).counter) :
    Values.call (indInnerShape p).counter (indStepShape p).counter ((indInnerG d b).den f ρ) (s.append (.cons n c)) =
      stepRequestValue d s (b.den f ρ) f ρ n := by
  let W:=(indStepShape p).witness
  let C:=(indGoalShape p).counter
  let r : Ren Γ (bindCtx (W++C) Γ):=liftRen (W++C) Γ
  let δ : DEnv (bindCtx (W++C) Γ):=bindEnv (W++C) ρ (s.append (.cons n c))
  let sy:=Pack.split W (Pack.args (W++C) Γ)
  unfold indInnerG
  erw [Pack.abstract_den,stepRequestExact]
  have spl:=Pack.den_split W f δ (Pack.args (W++C) Γ)
  erw [Pack.args_den,Values.split_append] at spl
  have ss : sy.1.den f δ=s:=congrArg Prod.fst spl
  have sn : sy.2.den f δ=(Values.cons (A:=.nat) n c):=congrArg Prod.snd spl
  have eb : (b.rename r).den f δ=b.den f ρ:=Pack.rename_den r b f ρ δ (fun {_} i=>liftRen_den (W++C) Γ ρ (s.append (.cons n c)) i)
  change stepRequestValue (d.rename r.under) (sy.1.den f δ) ((b.rename r).den f δ) f δ ((headPack sy.2).den f δ)=_
  have en : (headPack sy.2).den f δ=n :=
    (headPackExact sy.2 f δ).trans (congrArg headVal sn)
  erw [ss,eb,en,stepRequestRename d r f ρ δ (fun {_} i=>liftRen_den (W++C) Γ ρ (s.append (.cons n c)) i)]

theorem outerGExact {Γ p} (d : SigmaBridge (.nat::Γ) p)
    (f : Nat→Nat) (ρ : DEnv Γ) (b : Values (shape p).witness) (y : Values (indInnerShape p).counter) :
    Values.call (indFullShape p).counter (shape p).counter ((indOuterG d).den f ρ) (b.append y) =
      d.counter f (extendD ρ 0) b := by
  let W:=(shape p).witness
  let C:=(indInnerShape p).counter
  let r : Ren Γ (bindCtx (W++C) Γ):=liftRen (W++C) Γ
  let δ : DEnv (bindCtx (W++C) Γ):=bindEnv (W++C) ρ (b.append y)
  unfold indOuterG
  erw [Pack.abstract_den,challengeAtExact]
  have spl:=Pack.den_split W f δ (Pack.args (W++C) Γ)
  erw [Pack.args_den,Values.split_append] at spl
  have hb : (Pack.split W (Pack.args (W++C) Γ)).1.den f δ=b:=congrArg Prod.fst spl
  change (d.rename r.under).counter f (extendD δ 0) ((Pack.split W (Pack.args (W++C) Γ)).1.den f δ)=_
  unfold SigmaBridge.counter
  rw [hb,(d.rename_exact r.under f (extendD ρ 0) (extendD δ 0)
    (by intro A i; cases i with | here=>rfl | there i=>exact liftRen_den (W++C) Γ ρ (b.append y) i)).2.2.1]

#print axioms innerFExact
#print axioms innerGExact
#print axioms outerGExact
end Ground.Elementary.Functional
