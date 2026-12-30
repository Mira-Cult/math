import SourceProofTransport.Calculus.GentzenStockCutProfiles

namespace Aperture.Tier.GentzenTypedECompositional.StockProfiles
open Z3Source
open Aperture.Pure.Oracle (E Data)
open Aperture.Pure (extend)
open StockHanded (Profile eqAnswer)

private theorem seq {ρ : Env} {m b : E} {P Q : Candidate} {n l : Nat}
    (h : Budget (.run m ρ) n P)
    (more : ∀ y, P y → Budget (.run b (extend y ρ)) l Q) :
    Budget (.run (.bind m b) ρ) (n+l+1) Q := h.chain more Bill.bind

/-- Pure fixed-answer negation: the positive ¬A is the actual
negative A, not a new opaque right value. -/
structure NegProfile (F : Family) (R : Candidate) where
  stored : (a : Fm) → (F.Quote a → Nat) → F.Quote (.neg a)
  exposes : (a : Fm) → F.Quote (.neg a) → F.Quote a → Nat
  carry : ∀ a q k, consumer F R a q k → F.Value (.neg a) (stored a q) k
  read : ∀ a q k, F.Value (.neg a) q k → consumer F R a (exposes a q) k

def Quoted.negLeft {F R c L K a} {d : Source.Proof c L (a::K)}
    (model : NegProfile F R) (body : Quoted F R d) :
    Quoted F R (Source.negL d) where
  quote p q := body.quote p.tail (.cons (model.exposes a p.head) q)
  sound Δ l k ρ p q fitL fitK :=
    body.sound Δ l.tail (.add l.top l.typed k) ρ
      p.tail (.cons (model.exposes a p.head) q) fitL.tail
      ⟨model.read a p.head (ρ l.top) fitL.head,fitK⟩

def Quoted.negRight {F R c L K a} {d : Source.Proof c (a::L) K}
    (model : NegProfile F R) (body : Quoted F R d) :
    Quoted F R (Source.negR d) where
  quote p q := q.head (model.stored a (fun x => body.quote (.cons x p) q.tail + 1)) + 3
  sound Δ l k ρ p q fitL fitK := by
    let t := d.term (Δ.push (Source.ty a)) (.add 0 rfl (l.up _)) (k.tail.up _)
    let fnQuote := fun x => body.quote (.cons x p) q.tail + 1
    have fnOk : consumer F R a fnQuote (.clos t ρ) := by
      intro u x hx
      exact (body.sound (Δ.push (Source.ty a)) (.add 0 rfl (l.up _)) (k.tail.up _)
        (extend x ρ) (.cons u p) q.tail ⟨hx,fitL.up _ x⟩ (fitK.tail.up _ x)).map
          (Bill.beta (b:=t) (ρ:=ρ) (x:=x)) (fun _ y => y)
    have result := seq
      (Budget.leaf (Bill.lam (ρ:=ρ) (m:=t)) (model.carry _ fnQuote _ fnOk))
      (fun f hf => ((fitK.head (model.stored a fnQuote)) f hf).map
        (Bill.call (ρ:=extend f ρ) (i:=k.top+1) (j:=0)) (fun _ z => z))
    have fee : 1+(q.head (model.stored a fnQuote)+1)+1 =
        q.head (model.stored a fnQuote)+3 := by omega
    exact fee ▸ result

/-- Positive functions choose an output profile from the input profile,
and pay their own hereditary invocation at that very profile. -/
structure ImpProfile (F : Family) where
  result : (a b : Fm) → F.Quote (.imp a b) → F.Quote a → F.Quote b
  fee : (a b : Fm) → F.Quote (.imp a b) → F.Quote a → Nat
  actual : ∀ a b f v, F.Value (.imp a b) f v → ∀ x,
    BFn (fee a b f x) (F.Value a x) (F.Value b (result a b f x)) v

/-- The actual original ImpL clause passes its new receiver to the
antecedent producer. This quote does not bound a number of demands. -/
def Quoted.impLeft {F R c L K a b} {d : Source.Proof c L (a::K)}
    {e : Source.Proof c (b::L) K} (model : ImpProfile F)
    (antecedent : Quoted F R d) (consequent : Quoted F R e) :
    Quoted F R (Source.impL d e) where
  quote p q := antecedent.quote p.tail
    (.cons (fun x => model.fee a b p.head x +
      consequent.quote (.cons (model.result a b p.head x) p.tail) q + 3) q) + 2
  sound Δ l k ρ p q fitL fitK := by
    let t := e.term ((Δ.push (Source.ty a)).push (Source.ty b))
        (.add 0 rfl ((l.tail.up _).up _)) ((k.up _).up _)
    let fnQuote := fun x => model.fee a b p.head x +
      consequent.quote (.cons (model.result a b p.head x) p.tail) q + 3
    have fnOk : consumer F R a fnQuote (.clos (.bind (.call (l.top+1) 0) t) ρ) := by
      intro u
      exact StockHanded.implication_receiver (model.actual a b p.head _ fitL.head u)
        (fun x y _hx hy => consequent.sound ((Δ.push (Source.ty a)).push (Source.ty b))
          (.add 0 rfl ((l.tail.up _).up _)) ((k.up _).up _) (extend y (extend x ρ))
          (.cons (model.result a b p.head u) p.tail) q
          ⟨hy,(fitL.tail.up _ x).up _ y⟩ ((fitK.up _ x).up _ y))
    have result := seq (Budget.leaf (Bill.lam (m:=.bind (.call (l.top+1) 0) t) (ρ:=ρ)) fnOk)
      (fun f hf => antecedent.sound (Δ.push (Source.dual a)) (l.tail.up _) (.add 0 rfl (k.up _))
        (extend f ρ) p.tail (.cons fnQuote q) (fitL.tail.up _ f) ⟨hf,fitK.up _ f⟩)
    have fee : 1+antecedent.quote p.tail (.cons fnQuote q)+1 =
        antecedent.quote p.tail (.cons fnQuote q)+2 := by omega
    exact fee ▸ result

/-- A pointwise covariance certificate on the exact substitution
instance. A proposition-only equality of formulas is not this field. -/
structure NumTransport (F : Family) (w : Source.Assignment) (u v : NumTm) (a : Fm) where
  move : F.Quote (a.subst .nat 0 (.num u)) → F.Quote (a.subst .nat 0 (.num v))
  actual : ∀ p x, Source.num w.nums u = Source.num w.nums v →
    F.Value (a.subst .nat 0 (.num u)) p x →
    F.Value (a.subst .nat 0 (.num v)) (move p) x

structure NumProfile (F : Family) (w : Source.Assignment) (R : Candidate) where
  fee : (u v : NumTm) → F.Quote (.eqN u v) → Nat → Nat
  actual : ∀ u v q x, F.Value (.eqN u v) q x →
    Profile (fee u v q) (eqAnswer (Source.num w.nums u) (Source.num w.nums v)) R x

def Quoted.moveNum {F w R} (model : NumProfile F w R) (c : Ctx) (u v : NumTm) (a : Fm)
    (cov : NumTransport F w u v a) : Quoted F R (Source.moveN c u v a) where
  quote p q := model.fee u v p.head (q.head (cov.move p.tail.head)+2)+3
  sound Δ l k ρ p q fitL fitK := by
    rw [StockHanded.canonical_source_clause]
    let m := q.head (cov.move p.tail.head)
    have actual : BFn (m+2) (eqAnswer (Source.num w.nums u) (Source.num w.nums v)) R
        (.clos (StockHanded.movedReceiver k.top l.tail.top) ρ) := by
      intro z hz
      have value := cov.actual p.tail.head (ρ l.tail.top) hz.2 fitL.tail.head
      have call : Budget (.run (StockHanded.movedReceiver k.top l.tail.top) (extend z ρ))
          (m+1) R :=
        ((fitK.head (cov.move p.tail.head)) (ρ l.tail.top) value).map
          (Bill.call (ρ:=extend z ρ) (i:=k.top+1) (j:=l.tail.top+1)) (fun _ h => h)
      exact call.map Bill.beta (fun _ h => h)
    exact StockHanded.run_exact_handoff actual
      (model.actual u v p.head (ρ l.top) fitL.head (m+2))

def eqNumProfile (g : Aperture.Descent.Stream) (w : Source.Assignment) (R : Candidate) :
    NumProfile (eqFamily g w R) w R where
  fee _ _ := id
  actual _ _ _ _ h := h

def eqClosedZeroTransport (g : Aperture.Descent.Stream) (w : Source.Assignment)
    (R : Candidate) (u v : NumTm) :
    NumTransport (eqFamily g w R) w u v (Fm.eqN .zero .zero) where
  move := id
  actual _ _ _ h := h

#print axioms Quoted.negLeft
#print axioms Quoted.negRight
#print axioms Quoted.impLeft
#print axioms Quoted.moveNum

end Aperture.Tier.GentzenTypedECompositional.StockProfiles
