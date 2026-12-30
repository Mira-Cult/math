import SourceProofTransport.Calculus.GentzenStockHandedCompose
import GradedClocks.Internal.ApertureTierExchange

namespace Aperture.Tier.GentzenTypedECompositional.StockHanded.Higher
open Z3Source
open Aperture.Pure.Oracle (E Data)
open Aperture.Pure (extend)
open Source.Exchange (Evidence)

private theorem seq {ρ : Env} {m b : E} {P Q : Candidate} {n l : Nat}
    (h : Budget (.run m ρ) n P)
    (more : ∀ y, P y → Budget (.run b (extend y ρ)) l Q) :
    Budget (.run (.bind m b) ρ) (n+l+1) Q :=
  h.chain more Bill.bind

def fieldFee (rev : Bool) (fwd backward k : Nat) := Source.Exchange.side rev fwd backward + k + 4

def PairQuote (rev : Bool) (P Q R : Candidate) (pair fwd backward k : Nat) : Candidate :=
  BFn pair
    (BFn 2 (BFn fwd P Q)
      (BFn (fieldFee rev fwd backward k) (BFn backward Q P) R)) R

def StableQuote (rev : Bool) (P Q R : Candidate) (stable pair k : Nat) : Candidate :=
  BFn stable (BFn (pair+4) (BFn k (Source.Exchange.side rev Q P) R) R) (Source.Exchange.side rev Q P)

def branchBody (rev : Bool) (x : Nat) : E :=
  .bind (.call (Source.Exchange.side rev 1 0) (x+3)) (.call 3 0)

def pairBody (rev : Bool) (x : Nat) : E := .lam (.lam (branchBody rev x))

def handedBody (rev : Bool) (f x : Nat) : E :=
  .bind (pairBody rev x) (.call (f+2) 0)

theorem actual_project_code (rev : Bool) (s f x : Nat) :
    Source.Exchange.project rev s f x = .bind (.lam (handedBody rev f x)) (.call (s+1) 0) := rfl

/-- Exact actual source direction. The fixed proof floor charges only
the branch field used, neither an invented opposite proof nor both
field applications. Ordinary pair field deliveries still occur. -/
theorem handed_project {P Q R : Candidate} {ρ : Env} {s f x stable pair a b k : Nat}
    (rev : Bool) (inPort : Source.Exchange.side rev P Q (ρ x))
    (proofPair : PairQuote rev P Q R pair a b k (ρ f))
    (stabilizer : StableQuote rev P Q R stable pair k (ρ s)) :
    Budget (.run (Source.Exchange.project rev s f x) ρ) (stable+3) (Source.Exchange.side rev Q P) := by
  have adapter : BFn (pair+4) (BFn k (Source.Exchange.side rev Q P) R) R (.clos (handedBody rev f x) ρ) := by
    intro K hK
    let base := extend K ρ
    have usePair : BFn 2 (BFn a P Q)
        (BFn (fieldFee rev a b k) (BFn b Q P) R)
          (.clos (.lam (branchBody rev x)) base) := by
      intro F hF
      apply Budget.leaf (Bill.beta .lam)
      intro B hB
      let env := extend B (extend F base)
      have field : BFn (Source.Exchange.side rev a b) (Source.Exchange.side rev P Q) (Source.Exchange.side rev Q P) (env (Source.Exchange.side rev 1 0)) := by
        cases rev
        · simpa [Source.Exchange.side,env,extend] using hF
        · simpa [Source.Exchange.side,env,extend] using hB
      have gets : Budget (.run (.call (Source.Exchange.side rev 1 0) (x+3)) env) (Source.Exchange.side rev a b + 1) (Source.Exchange.side rev Q P) :=
        (field (ρ x) inPort).map (Bill.call (ρ:=env) (i:=Source.Exchange.side rev 1 0) (j:=x+3)) (fun _ p => p)
      have out := (seq gets
        (fun w hw => (hK w hw).map (Bill.call (ρ:=extend w env) (i:=3) (j:=0))
          (fun _ p => p))).map (Bill.beta (b:=branchBody rev x)) (fun _ p => p)
      have fee : Source.Exchange.side rev a b+1+(k+1)+1+1 = fieldFee rev a b k := by unfold fieldFee; omega
      exact fee ▸ out
    have applies := (seq (Budget.leaf Bill.lam usePair)
      (fun y hy => (proofPair y hy).map (Bill.call (ρ:=extend y base) (i:=f+2) (j:=0))
        (fun _ p => p))).map (Bill.beta (b:=handedBody rev f x)) (fun _ p => p)
    have fee : 1+(pair+1)+1+1 = pair+4 := by omega
    exact fee ▸ applies
  rw [actual_project_code]
  have out := seq (Budget.leaf Bill.lam adapter)
    (fun y hy => (stabilizer y hy).map (Bill.call (ρ:=extend y ρ) (i:=s+1) (j:=0))
      (fun _ p => p))
  have fee : 1+(stable+1)+1 = stable+3 := by omega
  exact fee ▸ out

theorem selected_high_route {c : Z3Source.Ctx} {e a b : Fm}
    (rev : Bool) (p : Evidence c e a b) (s : Source.Stable c (Source.Exchange.side rev b a))
    (Δ : Source.Frame c) (ρ : Env) (f x : Nat) {P Q R : Candidate}
    {pairCalc stabCalc pair stable fwd backward k : Nat}
    (input : Source.Exchange.side rev P Q (ρ x))
    (getPair : Budget (.run (p.term Δ f) ρ) pairCalc (PairQuote rev P Q R pair fwd backward k))
    (getSt : ∀ y, PairQuote rev P Q R pair fwd backward k y →
      Budget (.run (s.term (Δ.push (Source.biT (Source.ty a) (Source.ty b)))) (extend y ρ))
        stabCalc (StableQuote rev P Q R stable pair k)) :
    Budget (.run ((Source.Exchange.select rev p s).term Δ f x) ρ)
      (pairCalc+stabCalc+stable+5) (Source.Exchange.side rev Q P) := by
  have p := seq getPair (fun y hy => seq (getSt y hy)
    (fun z hz => handed_project (ρ:=extend z (extend y ρ)) (s:=0) (f:=1) (x:=x+2) rev
      input hy hz))
  have cost : pairCalc + (stabCalc + (stable+3) + 1) + 1 = pairCalc+stabCalc+stable+5 := by omega
  exact cost ▸ p

/-- The actual two method applications follow a syntactic specialization
that erases to ret. Same-number/type-equal methods cannot be substituted
for the scoped source slots at s and d in the conclusion. -/
theorem two_method_quote {S G R : Candidate} {ρ : Env} {f s d a b : Nat}
    (fwd : BFn a S (BFn b G R) (ρ f)) (st : S (ρ s)) (gd : G (ρ d)) :
    Budget (.run (Source.use f s d) ρ) (a+b+5) R := by
  unfold Source.use
  have out := seq (Budget.leaf (show Bill (.run (.ret f) ρ) (.leaf (ρ f)) 1 from .ret) fwd)
    (fun u hu => seq
      ((hu (ρ s) st).map (Bill.call (ρ:=extend u ρ) (i:=0) (j:=s+1)) (fun _ x => x))
      (fun v hv => (hv (ρ d) gd).map (Bill.call (ρ:=extend v (extend u ρ)) (i:=0) (j:=d+2))
        (fun _ x => x)))
  have c : 1 + (a+1+(b+1)+1)+1 = a+b+5 := by omega
  exact c ▸ out

theorem two_scope_guard_quote {S G T D Eqp Pair : Candidate} {ρ : Env}
    {h s d u w f a b c e q : Nat}
    (guard : BFn a S (BFn b G (BFn c T (BFn e D (BFn q Eqp Pair)))) (ρ h))
    (leftSt : S (ρ s)) (leftGd : G (ρ d)) (rightSt : T (ρ u)) (rightGd : D (ρ w))
    (eq : Eqp (ρ f)) :
    Budget (.run (Source.Exchange.useGuard h s d u w f) ρ) (a+b+c+e+q+13) Pair := by
  unfold Source.Exchange.useGuard
  have out := seq (two_method_quote guard leftSt leftGd)
    (fun old hOld => seq (two_method_quote (ρ:=extend old ρ) (f:=0) (s:=u+1) (d:=w+1)
      hOld rightSt rightGd)
      (fun next hn => (hn (ρ f) eq).map
        (Bill.call (ρ:=extend next (extend old ρ)) (i:=0) (j:=f+2)) (fun _ x => x)))
  have c : (a+b+5)+(c+e+5+(q+1)+1)+1 = a+b+c+e+q+13 := by omega
  exact c ▸ out

theorem deliver_route {c : Z3Source.Ctx} {e a b : Fm} (t : Source.Exchange.To c e a b)
    (Δ : Source.Frame c) (l : Source.Ls Δ [e,a]) (k : Source.Rs Δ [b])
    {ρ : Env} {B R : Candidate} {q p : Nat}
    (route : Budget (.run (t.term Δ l.top l.tail.top) ρ) q B)
    (sink : BFn p B R (ρ k.top)) :
    Budget (.run ((Source.Exchange.proof t).term Δ l k) ρ) (q+p+2) R := by
  have actual := seq route (fun x hx =>
    (sink x hx).map (Bill.call (ρ:=extend x ρ) (i:=k.top+1) (j:=0)) (fun _ z => z))
  have fee : q+(p+1)+1 = q+p+2 := by omega
  exact fee ▸ actual

#print axioms handed_project
#print axioms selected_high_route
#print axioms two_scope_guard_quote
#print axioms deliver_route

end Aperture.Tier.GentzenTypedECompositional.StockHanded.Higher
