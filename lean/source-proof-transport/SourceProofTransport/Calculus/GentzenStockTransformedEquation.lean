import SourceProofTransport.Calculus.GentzenStockEquationOffer

namespace Aperture.Tier.GentzenTypedECompositional.StockHanded
open Z3Source
open Aperture.Pure.Oracle (E Data)
open Aperture.Pure (extend)
open Aperture.Tier.Source (fn dual ty)

private theorem seq {ρ : Env} {m b : E} {P Q : Candidate} {n l : Nat}
    (h : Budget (.run m ρ) n P)
    (more : ∀ y, P y → Budget (.run b (extend y ρ)) l Q) :
    Budget (.run (.bind m b) ρ) (n+l+1) Q :=
  h.chain more Bill.bind

/-- The original compiled Stock cut+transport as an open producer. In
particular its antecedent proof can be any admitted quantitative
candidate, not necessarily a literal reflexivity value, and the final
receiver can be any current exact quoted closure. -/
theorem compiled_body_produce {P R : Candidate} {old : Data} {ρ : Env} (p : P old) :
    Produce (fun m => m+15) P R body (extend old ρ) := by
  intro m k hk
  let pEnv := extend k (extend old ρ)
  let cut := Data.clos moveBody pEnv
  let eEnv := extend cut pEnv
  have receive : BFn (m+10) (Profile (fun n => n+4) (eqAnswer 0 0) R) R cut := by
    intro eq eqProf
    let inner := extend eq pEnv
    have fresh : BFn (m+2) (eqAnswer 0 0) R (.clos handedBody inner) := by
      intro v _
      have quot := (hk old p).map (Bill.call (ρ:=extend v inner) (i:=2) (j:=3)) (fun _ h => h)
      exact quot.map (Bill.beta (b:=handedBody)) (fun _ h => h)
    have exactMove : Budget (.run moveBody inner) (m+2+4+3) R := by
      exact run_exact_handoff (ρ:=inner) (e:=0) (k:=1) (x:=2) fresh (eqProf (m+2))
    have out := exactMove.map (Bill.beta (b:=moveBody) (ρ:=pEnv) (x:=eq)) (fun _ h => h)
    have e : m+2+4+3+1 = m+10 := by omega
    exact e ▸ out
  have goes : Budget (.run (.bind Source.yes (.call 1 0)) eEnv) (1+(m+10+1)+1) R := by
    have canonical : Profile (fun n => n+4) (eqAnswer 0 0) R (.clos eqCode eEnv) :=
      fun _ => canonical_quoting_eq
    have first : Budget (.run Source.yes eEnv) 1 (Profile (fun n => n+4) (eqAnswer 0 0) R) :=
      Budget.leaf .lam canonical
    exact seq first (fun e he =>
      (receive e he).map (Bill.call (ρ:=extend e eEnv) (i:=1) (j:=0)) (fun _ h => h))
  rw [exact_body]
  have prior : Budget (.run (.lam moveBody) pEnv) 1 (fun d => d = cut) :=
    Budget.leaf .lam rfl
  have out := seq prior (fun d h => by cases h; exact goes)
  have fee : 1 + (1 + (m + 10 + 1) + 1) + 1 = m+15 := by omega
  change Budget (.run (.bind (.lam moveBody) (.bind Source.yes (.call 1 0))) pEnv) (m+15) R
  exact fee ▸ out

def originalFrame : Source.Frame c := ((Source.Frame.start 2).push Oracle).push P

def realizedStockTransform : E :=
  Source.realize (Source.stable Source.numeric c A (by decide +kernel))
    actualCompiler originalFrame (.add 0 rfl .nil) .nil

theorem transformed_code :
    realizedStockTransform =
      .bind (.lam body) (.bind Source.Stabilize.join (.call 0 1)) := rfl

def transformed (old : Data) (ρ : Env) := realizedEq body (extend old ρ)

theorem actual_transformed_formation (old : Data) (ρ : Env) :
    Bill (.run realizedStockTransform (extend old ρ)) (.leaf (transformed old ρ)) 7 := by
  rw [transformed_code]
  exact realizes_actual_producer _ _

theorem no_reflexive_replacement (old : Data) (ρ cap : Env) :
    transformed old ρ ≠ .clos eqCode cap := by
  intro h
  obtain ⟨same,_⟩ := Data.clos.inj h
  cases same

/-- The literal Stock root result after the higher-order equality
realizer has a new proof body. Its source-derived quote is hereditary
in the eventual actual sink's cost, not measured from a sample run. -/
theorem scoped_transformed_quote {R : Candidate} {ρ : Env} {old : Data}
    (prior : Profile (fun m => m+4) (eqAnswer 0 0) R old) :
    Profile (fun m => m+26) (eqAnswer 0 0) R (transformed old ρ) := by
  intro m k hk
  have quote := latent_from_actual_compiled (material:=fun t => t+4)
    (compiled_body_produce (ρ:=ρ) prior)
  have e := quote m k hk
  have arith : (m+4+2)+15+5 = m+26 := by omega
  change Budget (.invoke (transformed old ρ) k) (m+26) R
  exact arith ▸ e

theorem source_eq_transformation {R : Candidate} (ρ cap : Env) :
    Bill (.run realizedStockTransform (extend (.clos eqCode cap) ρ))
      (.leaf (transformed (.clos eqCode cap) ρ)) 7 ∧
    Profile (fun m => m+26) (eqAnswer 0 0) R (transformed (.clos eqCode cap) ρ) :=
  ⟨actual_transformed_formation _ _,scoped_transformed_quote (fun _ => canonical_quoting_eq)⟩

#print axioms compiled_body_produce
#print axioms actual_transformed_formation
#print axioms no_reflexive_replacement
#print axioms source_eq_transformation

end Aperture.Tier.GentzenTypedECompositional.StockHanded
