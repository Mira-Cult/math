import SourceProofTransport.Calculus.GentzenStockCutOriginal

namespace Aperture.Tier.GentzenTypedECompositional.StockProfiles
open Z3Source
open Aperture.Pure.Oracle (E Data)
open Aperture.Pure (extend)

def PortsQuote.map {Q U : Fm → Type} (f : Fm → Fm)
    (m : (a : Fm) → Q a → U (f a)) {L : List Fm} :
    PortsQuote Q L → PortsQuote U (L.map f)
  | .nil => .nil
  | .cons (a:=a) x xs => .cons (m a x) (map f m xs)

theorem Fits.maps {Γ : List Ty} {T U : Fm → Ty} {Q S : Fm → Type}
    {ρ : Env} {P : (a : Fm) → Q a → Data → Prop} {B : (a : Fm) → S a → Data → Prop}
    (f : Fm → Fm) (ty : ∀ a, T a = U (f a)) (m : (a : Fm) → Q a → S (f a))
    (keep : ∀ a q x, P a q x → B (f a) (m a q) x)
    {L} {l : Source.Ports Γ T L} {p : PortsQuote Q L} (h : Fits ρ P l p) :
    Fits ρ B (l.map f ty) (p.map f m) := by
  induction l with
  | nil => cases p; exact h
  | add i t rest ih =>
    cases p with
    | cons q p => exact ⟨keep _ q _ h.1, ih h.2⟩

def numLift : Fm → Fm := Fm.lift .nat 0

/-- Quantitative naturality under the exact original numeric eigen
frame. The transport laws are for the very same actual payload, not a
fresh proof with the correct formula. -/
structure NumWorld (F : Family) (R : Candidate) where
  opened : Nat → Family
  shiftPos : (i : Nat) → (a : Fm) → F.Quote a → (opened i).Quote (numLift a)
  shiftNeg : (i : Nat) → (a : Fm) → (F.Quote a → Nat) → (opened i).Quote (numLift a) → Nat
  retainsPos : ∀ i a p x, F.Value a p x → (opened i).Value (numLift a) (shiftPos i a p) x
  retainsNeg : ∀ i a q x, consumer F R a q x →
    consumer (opened i) R (numLift a) (shiftNeg i a q) x

def NumElimFee {F R} (world : NumWorld F R) (a : Fm) :=
  (i : Nat) → (world.opened i).Quote a → Nat

def NumElim {F R} (world : NumWorld F R) (a : Fm) (q : NumElimFee world a) : Candidate :=
  fun k => ∀ i, Budget (.invoke k (.num i)) 2 (consumer (world.opened i) R a (q i))

/-- The positive existential contract prices only the consumer family
it actually applies. There is no supremum over all natural witnesses. -/
structure NumPack (F : Family) (R : Candidate) (world : NumWorld F R) where
  cost : (a : Fm) → F.Quote (.ex .nat a) → NumElimFee world a → Nat
  consume : ∀ a p v, F.Value (.ex .nat a) p v → ∀ q,
    BFn (cost a p q) (NumElim world a q) R v

private theorem seq {ρ : Env} {m b : E} {P Q : Candidate} {n l : Nat}
    (h : Budget (.run m ρ) n P)
    (more : ∀ y, P y → Budget (.run b (extend y ρ)) l Q) :
    Budget (.run (.bind m b) ρ) (n+l+1) Q := h.chain more Bill.bind

def Quoted.unpackNat {F R} {c : Ctx} {L K : List Fm} {a : Fm} {d : Source.Proof (c.push .nat)
    (a::L.map numLift) (K.map numLift)} (world : NumWorld F R)
    (package : NumPack F R world) (allows : c.allows .nat = true)
    (body : (i : Nat) → Quoted (world.opened i) R d) :
    Quoted F R (Source.Num.unpack allows d) where
  quote p q := package.cost a p.head (fun i x =>
    (body i).quote (.cons x (p.tail.map numLift (world.shiftPos i)))
      (q.map numLift (world.shiftNeg i)) + 1) + 3
  sound Δ l k ρ p q fitL fitK := by
    let task := d.term ((Δ.pushNum allows).push (Source.ty a))
      (.add 0 rfl ((Source.Num.above allows l.tail).up _))
      ((Source.Num.below allows k).up _)
    let quoteK := fun i x => (body i).quote
      (.cons x (p.tail.map numLift (world.shiftPos i))) (q.map numLift (world.shiftNeg i)) + 1
    have chosen : NumElim world a quoteK (.clos (.lam task) ρ) := by
      intro i
      apply Budget.leaf (show Bill (.invoke (.clos (.lam task) ρ) (.num i))
        (.leaf (.clos task (extend (.num i) ρ))) 2 from .beta .lam)
      intro u x hx
      have above := (fitL.tail.maps numLift (fun z => (Source.Num.tyLift 0 z).symm)
        (world.shiftPos i) (world.retainsPos i)).up Source.N (.num i)
      have below := (fitK.maps (U:=Source.dual) (S:=fun z => (world.opened i).Quote z → Nat)
        (B:=consumer (world.opened i) R) numLift (fun z =>
        congrArg (fun t => Source.fn t Source.N) (Source.Num.tyLift 0 z).symm)
        (world.shiftNeg i) (world.retainsNeg i)).up Source.N (.num i)
      exact ((body i).sound ((Δ.pushNum allows).push (Source.ty a))
        (.add 0 rfl ((Source.Num.above allows l.tail).up _))
        ((Source.Num.below allows k).up _) (extend x (extend (.num i) ρ))
        (.cons u (p.tail.map numLift (world.shiftPos i))) (q.map numLift (world.shiftNeg i))
        ⟨hx,above.up _ x⟩ (below.up _ x)).map
        (Bill.beta (b:=task) (x:=x)) (fun _ y => y)
    have result := seq (Budget.leaf (Bill.lam (ρ:=ρ) (m:=.lam task)) chosen)
      (fun k' hk' => (((package.consume a p.head (ρ l.top) fitL.head) quoteK) k' hk').map
        (Bill.call (ρ:=extend k' ρ) (i:=l.top+1) (j:=0)) (fun _ y => y))
    have fee : 1+(package.cost a p.head quoteK+1)+1 = package.cost a p.head quoteK+3 := by omega
    exact fee ▸ result

#print axioms Fits.maps
#print axioms Quoted.unpackNat
end Aperture.Tier.GentzenTypedECompositional.StockProfiles
