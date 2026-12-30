import SourceProofTransport.Calculus.GentzenStockHigherHanded

import GradedClocks.Internal.ApertureTierNumRules
namespace Aperture.Tier.GentzenTypedECompositional.StockHanded
open Z3Source
open Aperture.Pure.Oracle (E Data)
open Aperture.Pure (extend)

def Profile (fee : Nat → Nat) (D R : Candidate) : Candidate :=
  fun x => ∀ m, BFn (fee m) (BFn m D R) R x

/-- Checked open source producer in exactly the old capture. It
receives an arbitrary actual typed receiver satisfying its finite
latent quote; an observation at one convenient receiver is not enough. -/
def Produce (cost : Nat → Nat) (P R : Candidate) (compiled : E) (ρ : Env) :=
  ∀ m k, BFn m P R k → Budget (.run compiled (extend k ρ)) (cost m) R

def collectBody : E := .bind (.lam (.call 0 1)) (.call 2 0)
def retainedProducer (compiled : E) (ρ : Env) : Data := .clos compiled ρ
def realizedEq (compiled : E) (ρ : Env) : Data :=
  let h := retainedProducer compiled ρ
  .clos collectBody (extend h (extend h ρ))

private theorem seq {ρ : Env} {m b : E} {P Q : Candidate} {n l : Nat}
    (h : Budget (.run m ρ) n P)
    (more : ∀ y, P y → Budget (.run b (extend y ρ)) l Q) :
    Budget (.run (.bind m b) ρ) (n+l+1) Q :=
  h.chain more Bill.bind

private theorem billBindLeaf {ρ : Env} {f b : E} {v out : Data} {n q : Nat}
    (e : Bill (.run f ρ) (.leaf v) n)
    (k : Bill (.run b (extend v ρ)) (.leaf out) q) :
    Bill (.run (.bind f b) ρ) (.leaf out) (n+q+1) := by
  refine Bill.bind (k:=fun _ => .leaf out) e ?_
  intro y h
  cases h
  exact k

theorem realizes_actual_producer (compiled : E) (ρ : Env) :
    Bill (.run (.bind (.lam compiled) (.bind Source.Stabilize.join (.call 0 1))) ρ)
      (.leaf (realizedEq compiled ρ)) 7 := by
  let d := retainedProducer compiled ρ
  have uses : Bill (.run (.call 0 1)
      (extend (.clos (.lam collectBody) (extend d ρ)) (extend d ρ)))
      (.leaf (realizedEq compiled ρ)) 3 := .call (.beta .lam)
  exact billBindLeaf (v:=d) .lam (billBindLeaf .lam uses)

theorem latent_from_actual_compiled {D R : Candidate} {compiled : E} {ρ : Env}
    {offer material : Nat → Nat} (original : Produce offer (Profile material D R) R compiled ρ) :
    Profile (fun m => offer (material m+2)+5) D R (realizedEq compiled ρ) := by
  intro m k hk
  let d := retainedProducer compiled ρ
  let sr := extend k (extend d (extend d ρ))
  have callback : BFn (material m+2) (Profile material D R) R (.clos (.call 0 1) sr) := by
    intro x hx
    have actual : Budget (.run (.call 0 1) (extend x sr)) (material m+1) R :=
      (hx m k hk).map (Bill.call (ρ:=extend x sr) (i:=0) (j:=1)) (fun _ h => h)
    exact actual.map Bill.beta (fun _ h => h)
  have collect := seq (Budget.leaf Bill.lam callback)
    (fun f hf => ((original (material m+2) f hf).map
      (Bill.beta (b:=compiled) (ρ:=ρ) (x:=f)) (fun _ h => h)).map
      (Bill.call (ρ:=extend f sr) (i:=2) (j:=0)) (fun _ h => h))
  have final := collect.map (Bill.beta (b:=collectBody)
    (ρ:=extend d (extend d ρ)) (x:=k)) (fun _ h => h)
  have count : 1 + (offer (material m + 2)+1+1)+1+1 = offer (material m+2)+5 := by omega
  change Budget (.invoke (realizedEq compiled ρ) k) (offer (material m+2)+5) R
  exact count ▸ final

/-- The genuinely transformed equality value produced by the public
realize clause for an arbitrary original Stock-compiled proof. Its
handler quote is independent of any one previously evaluated answer. -/
theorem source_realized_equality {c : Ctx} {L K : List Fm} {u v : NumTm}
    (check : (Fm.eqN u v).wf c = true) (d : Source.Proof c L (.eqN u v :: K))
    (Δ : Source.Frame c) (l : Source.Ls Δ L) (k : Source.Rs Δ K)
    (ρ : Env) (D R : Candidate) (offer material : Nat → Nat)
    (ready : Produce offer (Profile material D R) R
      (d.term (Δ.push (Source.dual (.eqN u v))) (l.up _)
        (.add 0 rfl (k.up _))) ρ) :
    let exactD := d.term (Δ.push (Source.dual (.eqN u v))) (l.up _)
        (.add 0 rfl (k.up _))
    Bill (.run (Source.realize (Source.stable Source.numeric c (.eqN u v) check) d Δ l k) ρ)
      (.leaf (realizedEq exactD ρ)) 7 ∧
    Profile (fun m => offer (material m+2)+5) D R (realizedEq exactD ρ) :=
  ⟨realizes_actual_producer _ ρ,latent_from_actual_compiled ready⟩

/-- The original ImpL syntax installs and actually passes the computed
receiver. The logical relation tracks its exact future invocation
price; repeated demands live inside the original producer functional,
not in an assumption that all continuations are consumed once. -/
theorem implication_source_profile {c : Ctx} {L K : List Fm} {a b : Fm}
    (d : Source.Proof c L (a::K)) (e : Source.Proof c (b::L) K)
    (Δ : Source.Frame c) (l : Source.Ls Δ (.imp a b::L)) (k : Source.Rs Δ K)
    {ρ : Env} {P Q R : Candidate} {f q : Nat} (cost : Nat → Nat)
    (function : BFn f P Q (ρ l.top))
    (oldConsequent : ∀ x y, P x → Q y →
      Budget (.run (e.term ((Δ.push (Source.ty a)).push (Source.ty b))
        (.add 0 rfl ((l.tail.up _).up _)) ((k.up _).up _)) (extend y (extend x ρ))) q R)
    (antecedentProducer : Produce cost P R
      (d.term (Δ.push (Source.dual a)) (l.tail.up _) (.add 0 rfl (k.up _))) ρ) :
    Budget (.run ((Source.impL d e).term Δ l k) ρ) (cost (f+q+3)+2) R := by
  rw [exact_impL_scope]
  have receiver := implication_receiver function oldConsequent
  have actual := seq (Budget.leaf Bill.lam receiver)
    (fun h hh => antecedentProducer (f+q+3) h hh)
  have fee : 1+cost (f+q+3)+1 = cost (f+q+3)+2 := by omega
  exact fee ▸ actual

/-- More than one real invocation of the same handed callback. The
logical relation can distinguish this structural family from an
unjustified one-demand affine contract, even with equal printed proof. -/
def replayBody : E := .bind .zero (.bind (.call 1 0) (.call 2 1))

theorem repeats_handed_twice {ρ : Env} {R : Candidate} {a m : Nat} :
    BFn (m+m+6) (BFn m (eqAnswer a a) R) R (.clos replayBody ρ) := by
  intro k hk
  let guard := extend (.num 0) (extend k ρ)
  have exactWitness : eqAnswer a a (.num 0) := ⟨rfl,rfl⟩
  have fst : Budget (.run (.call 1 0) guard) (m+1) R :=
    (hk _ exactWitness).map (Bill.call (ρ:=guard) (i:=1) (j:=0)) (fun _ h => h)
  have again : ∀ y, R y → Budget (.run (.call 2 1) (extend y guard)) (m+1) R := by
    intro y _
    exact (hk _ exactWitness).map (Bill.call (ρ:=extend y guard) (i:=2) (j:=1)) (fun _ h => h)
  have full := (seq (Budget.leaf (Bill.zero (ρ:=extend k ρ)) exactWitness)
    (fun z hz => by cases hz.1; exact seq fst again)).map (Bill.beta (b:=replayBody)) (fun _ h => h)
  have fee : 1+((m+1)+(m+1)+1)+1+1 = m+m+6 := by omega
  exact fee ▸ full

#print axioms source_realized_equality
#print axioms implication_source_profile
#print axioms repeats_handed_twice

end Aperture.Tier.GentzenTypedECompositional.StockHanded
