import SourceProofTransport.Calculus.GentzenStockEquationFamily

namespace Aperture.Tier.GentzenTypedECompositional.StockHanded
open Z3Source
open Aperture.Pure.Oracle (E Data)
open Aperture.Pure (extend)

private theorem seq {ρ : Env} {m b : E} {P Q : Candidate} {n l : Nat}
    (h : Budget (.run m ρ) n P)
    (more : ∀ y, P y → Budget (.run b (extend y ρ)) l Q) :
    Budget (.run (.bind m b) ρ) (n+l+1) Q :=
  h.chain more Bill.bind

/-- The exact original Cut quote. The right proof under the chosen
positive input gives a latent handler; the original left source reacts
with its actual producer function (not a one-invocation convention). -/
theorem cut_producer_quote {c : Ctx} {L K : List Fm} {a : Fm}
    (d : Source.Proof c L (a::K)) (e : Source.Proof c (a::L) K)
    (Δ : Source.Frame c) (l : Source.Ls Δ L) (k : Source.Rs Δ K)
    {ρ : Env} {P R : Candidate} {q : Nat} (cost : Nat → Nat)
    (right : ∀ x, P x → Budget
      (.run (e.term (Δ.push (Source.ty a)) (.add 0 rfl (l.up _)) (k.up _))
        (extend x ρ)) q R)
    (left : Produce cost P R
      (d.term (Δ.push (Source.dual a)) (l.up _) (.add 0 rfl (k.up _))) ρ) :
    Budget (.run ((Source.cut d e).term Δ l k) ρ) (cost (q+1)+2) R := by
  let rightTerm := e.term (Δ.push (Source.ty a)) (.add 0 rfl (l.up _)) (k.up _)
  let leftTerm := d.term (Δ.push (Source.dual a)) (l.up _) (.add 0 rfl (k.up _))
  change Budget (.run (.bind (.lam rightTerm) leftTerm) ρ) (cost (q+1)+2) R
  have newPort : BFn (q+1) P R (.clos rightTerm ρ) := by
    intro x px
    exact (right x px).map Bill.beta (fun _ e => e)
  have out := seq (Budget.leaf Bill.lam newPort) (fun y hy => left (q+1) y hy)
  have cost : 1+cost (q+1)+1 = cost (q+1)+2 := by omega
  exact cost ▸ out

/-- Formal typeclass-free interface for a continuation known by a
scoped finite proof certificate. It is a derived candidate, not a
free Curry-Howard rank for any equal printed type. -/
theorem typed_local_handed {Γ : List QTy} {a b : QTy} {code : E} {n : Nat} {ρ : Env}
    (body : TypedQuote (a::Γ) code b n) (captures : QEnv Γ ρ) :
    BFn (n+1) (QVal a) (QVal b) (.clos code ρ) := by
  intro x hx
  exact (body.sound (captures.extend hx)).map Bill.beta (fun _ z => z)

/-- A bounded local typed Handed contour can be closed from the
syntax-derived producer and exact recipient alone. Arbitrary higher
producer functions still need their actual contract. -/
theorem typed_local_handed_source {Γ : List QTy} {a b : QTy} {code sender : E}
    {n count : Nat} {ρ : Env}
    (body : TypedQuote (a::Γ) code b n) (cap : QEnv Γ ρ)
    (producer : Produce (fun _ => count) (QVal a) (QVal b) sender ρ) :
    Budget (.run (.bind (.lam code) sender) ρ) (count+2) (QVal b) := by
  have out := seq (Budget.leaf Bill.lam (typed_local_handed body cap))
    (fun k h => producer (n+1) k h)
  have cost : 1+count+1 = count+2 := by omega
  exact cost ▸ out

#print axioms cut_producer_quote
#print axioms typed_local_handed
#print axioms typed_local_handed_source

end Aperture.Tier.GentzenTypedECompositional.StockHanded
