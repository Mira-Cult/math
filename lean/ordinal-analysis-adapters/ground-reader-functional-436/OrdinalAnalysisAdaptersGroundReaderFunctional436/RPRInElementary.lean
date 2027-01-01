import OrdinalAnalysisAdaptersGroundReaderFunctional436.WKLSimple
import OrdinalAnalysisAdaptersGroundReaderFunctional436.MajorantCorrectness
set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace Ground.Elementary
open Aperture.Bridge

/-- Embed actual RPR syntax in the existing ground-recursive elementary
term grammar with a supplied oracle term. This is structural syntax, not
a universal evaluator. -/
def fromRPR {Γ : List Ty} (o : Term Γ (.arr .nat .nat)) :
    {n : Nat}→RPR n→(Fin n→Term Γ .nat)→Term Γ .nat
  | _,.zero,_=>.zero
  | _,.succ,ts=>.app .succ (ts 0)
  | _,.proj i,ts=>ts i
  | _,.ask,ts=>.app o (ts 0)
  | _,.comp p qs,ts=>fromRPR o p (fun i=>fromRPR o (qs i) ts)
  | _,.recN b s,ts=>
    let r : Ren Γ (.nat::.nat::Γ):=fun {_} i=>.there (.there i)
    .recN (ts 0) (fromRPR o b (fun i=>ts i.succ))
      (.lam (.lam (fromRPR (o.rename r) s
        (Fin.cases (.var (.there .here)) (Fin.cases (.var .here) (fun i=>(ts i.succ).rename r))))))
termination_by structural _n p _ts => p

theorem fromRPR_den {Γ : List Ty} (o : Term Γ (.arr .nat .nat)) {n : Nat}
    (p : RPR n) (ts : Fin n→Term Γ .nat) (f : Nat→Nat) (ρ : DEnv Γ) :
    (fromRPR o p ts).den f ρ=p.eval (o.den f ρ) (fun i=>(ts i).den f ρ) := by
  induction p generalizing Γ with
  | zero=>rfl
  | succ=>rfl
  | proj i=>rfl
  | ask=>rfl
  | comp a bs ia ib=>
    rw [fromRPR,ia]
    congr 1
    funext i
    exact ib i o ts ρ
  | @recN l b s ib is=>
    let r : Ren Γ (.nat::.nat::Γ):=fun {_} i=>.there (.there i)
    simp only [fromRPR,Term.den,RPR.eval,ib]
    congr 1
    funext i a
    rw [is]
    have ro : (o.rename r).den f (extendD (extendD ρ a) i)=o.den f ρ :=
      Term.rename_den r o f ρ _ (fun {_} _=>rfl)
    rw [ro]
    congr 1
    funext j
    refine Fin.cases ?_ (fun j=>Fin.cases ?_ (fun k=>?_) j) j
    · rfl
    · rfl
    · exact Term.rename_den r (ts k.succ) f ρ _ (fun {_} _=>rfl)

#print axioms fromRPR
#print axioms fromRPR_den
end Ground.Elementary
