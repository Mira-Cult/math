import SourceProofTransport.Calculus.GentzenStockCutEigen
import GradedClocks.Internal.ApertureTierSetRules

namespace Aperture.Tier.GentzenTypedECompositional.StockProfiles
open Z3Source
open Aperture.Pure.Oracle (E Data)
open Aperture.Pure (extend)

/-- Unlike mere formula-port Fits, this indexed relation also covers
actual frame cells such as named stabilizer and guard methods. -/
structure FramePolicy (c : Ctx) where
  Profile : Type
  holds : Source.Frame c → Env → Profile → Prop
  push : ∀ Δ ρ p t x, holds Δ ρ p → holds (Δ.push t) (extend x ρ) p

def FramePolicy.plain (c : Ctx) : FramePolicy c where
  Profile := Unit
  holds _ _ _ := True
  push _ _ _ _ _ _ := trivial

structure FramedQuote (F : Family) (R : Candidate) {c L K} (π : FramePolicy c)
    (d : Source.Proof c L K) where
  quote : π.Profile → Pos F L → Neg F K → Nat
  sound : ∀ (Δ : Source.Frame c) (l : Source.Ls Δ L) (k : Source.Rs Δ K)
    (ρ : Env) (γ : π.Profile) (p : Pos F L) (q : Neg F K),
    π.holds Δ ρ γ → Fits ρ F.Value l p → Fits ρ (consumer F R) k q →
    Budget (.run (d.term Δ l k) ρ) (quote γ p q) R

def Quoted.inFrame {F R c L K} {d : Source.Proof c L K} (q : Quoted F R d)
    (π : FramePolicy c) : FramedQuote F R π d where
  quote _ := q.quote
  sound Δ l k ρ _ p r _ := q.sound Δ l k ρ p r

theorem Fits.promotes {Γ : List Ty} {T : Fm → Ty} {Q S : Fm → Type} {ρ : Env}
    {P : (a : Fm) → Q a → Data → Prop} {B : (a : Fm) → S a → Data → Prop}
    (t : SortTy) (shape : ∀ a, T (Source.next t a) = rename (bump t.level) (T a))
    (m : (a : Fm) → Q a → S (Source.next t a))
    (keep : ∀ a q x, P a q x → B (Source.next t a) (m a q) x)
    {L} {l : Source.Ports Γ T L} {p : PortsQuote Q L} (h : Fits ρ P l p) :
    Fits ρ B (l.promoted t shape) (p.map (Source.next t) m) := by
  induction l with
  | nil => cases p; exact h
  | add i ht rest ih =>
    cases p with
    | cons q qs => exact ⟨keep _ q _ h.1,ih h.2⟩

/-- One symbolic descriptor identifies one semantic object family. The
two checked actual methods are refinements at that same descriptor. -/
structure SetMethods (t : SortTy) (g : Aperture.Descent.Stream) (R : Candidate) where
  Desc : Type
  family : Desc → Source.Family t.level
  st : Desc → Candidate
  gd : Desc → Candidate
  trueSt : ∀ j s, st j s → Source.St g R t.level (family j) s
  trueGd : ∀ j d, gd j d → Source.Gd g R t.level (family j) d

structure SetWorld (F : Family) (R : Candidate) {c : Ctx} (π : FramePolicy c)
    (t : SortTy) (h : c.allows (.set t) = true) (M : SetMethods t g R) where
  opened : M.Desc → Family
  openFrame : M.Desc → FramePolicy (c.push (.set t))
  frame : (j : M.Desc) → π.Profile → (openFrame j).Profile
  shiftPos : (j : M.Desc) → (a : Fm) → F.Quote a → (opened j).Quote (Source.next t a)
  shiftNeg : (j : M.Desc) → (a : Fm) → (F.Quote a → Nat) →
    (opened j).Quote (Source.next t a) → Nat
  retainsPos : ∀ j a p x, F.Value a p x →
    (opened j).Value (Source.next t a) (shiftPos j a p) x
  retainsNeg : ∀ j a q x, consumer F R a q x →
    consumer (opened j) R (Source.next t a) (shiftNeg j a q) x
  enter : ∀ j Δ ρ p s d, π.holds Δ ρ p → M.st j s → M.gd j d →
    (openFrame j).holds (Source.Frame.enter t h Δ) (extend d (extend s ρ)) (frame j p)

def SetElimFee {F R c π t h g} {M : SetMethods t g R} (world : SetWorld F R (c:=c) π t h M) (a : Fm) :=
  (j : M.Desc) → (world.opened j).Quote a → Nat

def SetElim {F R c π t h g} {M : SetMethods t g R} (world : SetWorld F R (c:=c) π t h M)
    (a : Fm) (q : SetElimFee world a) : Candidate :=
  fun k => ∀ j, BFn 2 (M.st j) (BFn 2 (M.gd j) (consumer (world.opened j) R a (q j))) k

structure SetPack {F R c π t h g} {M : SetMethods t g R} (world : SetWorld F R (c:=c) π t h M) where
  cost : (a : Fm) → F.Quote (.ex (.set t) a) → SetElimFee world a → Nat
  consume : ∀ a p v, F.Value (.ex (.set t) a) p v → ∀ q,
    BFn (cost a p q) (SetElim world a q) R v

private theorem seq {ρ : Env} {m b : E} {P Q : Candidate} {n l : Nat}
    (h : Budget (.run m ρ) n P)
    (more : ∀ y, P y → Budget (.run b (extend y ρ)) l Q) :
    Budget (.run (.bind m b) ρ) (n+l+1) Q := h.chain more Bill.bind

def FramedQuote.openSet {F R g t} {c : Ctx} {L K : List Fm} {a : Fm}
    {π : FramePolicy c} {h : c.allows (.set t) = true} {M : SetMethods t g R}
    {d : Source.Proof (c.push (.set t)) (a::L.map (Source.next t)) (K.map (Source.next t))}
    (world : SetWorld F R π t h M) (package : SetPack world)
    (body : (j : M.Desc) → FramedQuote (world.opened j) R (world.openFrame j) d) :
    FramedQuote F R π (Source.abstractLeft t h d) where
  quote γ p q := package.cost a p.head (fun j x =>
    (body j).quote (world.frame j γ) (.cons x (p.tail.map (Source.next t) (world.shiftPos j)))
      (q.map (Source.next t) (world.shiftNeg j)) + 1) + 3
  sound Δ l k ρ γ p q ambient fitL fitK := by
    let task := d.term ((Source.Frame.enter t h Δ).push (Source.ty a))
      (.add 0 rfl ((Source.above t h l.tail).up _)) ((Source.below t h k).up _)
    let fee := fun j x => (body j).quote (world.frame j γ)
      (.cons x (p.tail.map (Source.next t) (world.shiftPos j)))
      (q.map (Source.next t) (world.shiftNeg j)) + 1
    have actual : SetElim world a fee (.clos (.lam (.lam task)) ρ) := by
      intro j s hs
      apply Budget.leaf (show Bill (.invoke (.clos (.lam (.lam task)) ρ) s)
        (.leaf (.clos (.lam task) (extend s ρ))) 2 from .beta .lam)
      intro d' hd
      apply Budget.leaf (show Bill (.invoke (.clos (.lam task) (extend s ρ)) d')
        (.leaf (.clos task (extend d' (extend s ρ)))) 2 from .beta .lam)
      intro u x hx
      have above := ((fitL.tail.promotes t (Source.liftTy t)
        (world.shiftPos j) (world.retainsPos j)).up (Source.stT t.level 0) s).up (Source.gdT t.level 0) d'
      have below := ((fitK.promotes (S:=fun z => (world.opened j).Quote z → Nat)
        (B:=consumer (world.opened j) R) t (Source.dualLift t)
        (world.shiftNeg j) (world.retainsNeg j)).up (Source.stT t.level 0) s).up (Source.gdT t.level 0) d'
      have legal := world.enter j Δ ρ γ s d' ambient hs hd
      exact ((body j).sound ((Source.Frame.enter t h Δ).push (Source.ty a))
        (.add 0 rfl ((Source.above t h l.tail).up _)) ((Source.below t h k).up _)
        (extend x (extend d' (extend s ρ))) (world.frame j γ)
        (.cons u (p.tail.map (Source.next t) (world.shiftPos j)))
        (q.map (Source.next t) (world.shiftNeg j))
        ((world.openFrame j).push _ _ _ _ _ legal) ⟨hx,above.up _ x⟩ (below.up _ x)).map
        (Bill.beta (b:=task) (x:=x)) (fun _ y => y)
    have result := seq (Budget.leaf (Bill.lam (ρ:=ρ) (m:=.lam (.lam task))) actual)
      (fun k' hk' => (((package.consume a p.head (ρ l.top) fitL.head) fee) k' hk').map
        (Bill.call (ρ:=extend k' ρ) (i:=l.top+1) (j:=0)) (fun _ y => y))
    have costs : 1+(package.cost a p.head fee+1)+1 = package.cost a p.head fee+3 := by omega
    exact costs ▸ result

/-- The lookup is at a named source occurrence in the supplied current
frame. No quote/profile for it is fabricated by Its formula. -/
structure NamedSet {c : Ctx} (π : FramePolicy c) {t g R} (M : SetMethods t g R) (i : Nat) where
  descriptor : π.Profile → M.Desc
  selectedSt : ∀ Δ ρ γ, π.holds Δ ρ γ → M.st (descriptor γ) (ρ (Δ.st t i))
  selectedGd : ∀ Δ ρ γ, π.holds Δ ρ γ → M.gd (descriptor γ) (ρ (Δ.gd t i))

abbrev atSetFm (t : SortTy) (i : Nat) (a : Fm) := a.subst (.set t) 0 (.setVar t i)

structure SetSpec (F : Family) {t g R} (M : SetMethods t g R) (i : Nat) (a : Fm) where
  result : M.Desc → F.Quote (.all (.set t) a) → F.Quote (atSetFm t i a)
  first : M.Desc → F.Quote (.all (.set t) a) → Nat
  second : M.Desc → F.Quote (.all (.set t) a) → Nat
  useCandidate : ∀ j q v, F.Value (.all (.set t) a) q v →
    BFn (first j q) (M.st j) (BFn (second j q) (M.gd j)
      (F.Value (atSetFm t i a) (result j q))) v

theorem actual_use {A B C : Candidate} {ρ : Env} {f s d first second : Nat}
    (method : BFn first A (BFn second B C) (ρ f)) (st : A (ρ s)) (gd : B (ρ d)) :
    Budget (.run (Source.use f s d) ρ) (first+second+5) C := by
  have q := seq (Budget.leaf (Bill.ret (ρ:=ρ) (i:=f)) method) (fun x hx =>
    seq ((hx (ρ s) st).map (Bill.call (ρ:=extend x ρ) (i:=0) (j:=s+1)) (fun _ h => h))
      (fun b hb => (hb (ρ d) gd).map (Bill.call (ρ:=extend b (extend x ρ)) (i:=0) (j:=d+2))
        (fun _ h => h)))
  have fee : 1+((first+1)+(second+1)+1)+1 = first+second+5 := by omega
  exact fee ▸ q

def FramedQuote.specializeSet {F R g t} {c : Ctx} {L K : List Fm} {a : Fm}
    {π : FramePolicy c} {M : SetMethods t g R}
    (permission : c.allows (.set t) = true) (i : Nat) (named : i < c.depth (.set t))
    {d : Source.Proof c (atSetFm t i a::L) K}
    (port : NamedSet π M i) (spec : SetSpec F M i a) (body : FramedQuote F R π d) :
    FramedQuote F R π (Source.specializeLeft t permission i named d) where
  quote γ p q := spec.first (port.descriptor γ) p.head + spec.second (port.descriptor γ) p.head +
    body.quote γ (.cons (spec.result (port.descriptor γ) p.head) p.tail) q + 6
  sound Δ l k ρ γ p q environment fitL fitK := by
    let desc := port.descriptor γ
    have live := actual_use (spec.useCandidate desc p.head (ρ l.top) fitL.head)
      (port.selectedSt Δ ρ γ environment) (port.selectedGd Δ ρ γ environment)
    have entire := seq live (fun x hx => body.sound
      (Δ.push (Source.ty (atSetFm t i a))) (.add 0 rfl (l.tail.up _)) (k.up _)
      (extend x ρ) γ (.cons (spec.result desc p.head) p.tail) q
      (π.push Δ ρ γ _ x environment) ⟨hx,fitL.tail.up _ x⟩ (fitK.up _ x))
    have fee : (spec.first desc p.head + spec.second desc p.head + 5) +
        body.quote γ (.cons (spec.result desc p.head) p.tail) q + 1 =
      spec.first desc p.head + spec.second desc p.head +
        body.quote γ (.cons (spec.result desc p.head) p.tail) q + 6 := by omega
    exact fee ▸ entire

#print axioms Fits.promotes
#print axioms FramedQuote.openSet
#print axioms FramedQuote.specializeSet
end Aperture.Tier.GentzenTypedECompositional.StockProfiles
