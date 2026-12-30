import SourceProofTransport.Calculus.GentzenEagerPairSIngress
import SourceProofTransport.Calculus.GentzenOrdinalEPlan

namespace Aperture.Pure.Oracle.EagerLocalSchedule
open Aperture.Pure
open EagerPairIngress (Span)
open EagerPairIngress.Inlet (tailK relayBody)
open Aperture.Descent (Stream)
open Aperture.Tier.GentzenTypedECompositional.OnlineQuote (Actual Mark)

theorem directCall (ρ : Locals) (i j : Nat) (k : Stack) :
    Span (.eval (compile (.call i j)) ρ k) 5 (.call (ρ i) (ρ j) k) :=
  .cons .app (.cons .var (.cons .arg (.cons .var (.cons .fn .nil))))

theorem directClosure {ρ : Locals} {i j : Nat} {m : S} {σ : Locals}
    (callee : ρ i = .clos m σ) (k : Stack) :
    Span (.eval (compile (.call i j)) ρ k) 6 (.eval m (extend (ρ j) σ) k) := by
  have first := directCall ρ i j k
  rw [callee] at first
  exact first.append (.cons .beta .nil)

structure BindInlet where
  m : E
  r : E
  ρ : Locals
  caller : Locals
  cacheSlot : Nat
  acceptSlot : Nat
  tail : Stack

namespace BindInlet
def authored (x : BindInlet) : Value := .clos (compile x.m) x.ρ
def left (x : BindInlet) : Value := .clos (compile x.r) x.ρ
def cache (x : BindInlet) : Value := x.caller x.cacheSlot
def accept (x : BindInlet) : Value := x.caller x.acceptSlot
def boot (x : BindInlet) : Stack := .arg (.var x.cacheSlot) x.caller
  (.arg (.var x.acceptSlot) x.caller x.tail)
def p (x : BindInlet) : Value := .clos (.lam tailK) (extend x.authored x.ρ)
def relay (x : BindInlet) : Value := .clos (.lam relayBody)
  (extend x.accept (extend x.cache (extend x.left (extend x.p x.ρ))))
def pScope (x : BindInlet) : Locals :=
  extend x.relay (extend x.cache (extend x.authored x.ρ))
def relayScope (x : BindInlet) : Locals := extend x.cache (extend x.authored
  (extend x.accept (extend x.cache (extend x.left (extend x.p x.ρ)))))
def saved (x : BindInlet) : Stack := .arg (.var 0) x.relayScope
  (.arg (.var 2) x.relayScope x.tail)

def start (x : BindInlet) : Config := .eval (compile (.bind (.lam x.m) x.r)) x.ρ x.boot
def packed (x : BindInlet) : Config :=
  .ret x.p (.fn (.clos (.lam (.lam (.lam
    (.app (.app (.var 3) (.var 1)) (.lam (.lam relayBody)))))) x.ρ)
    (.arg (.lam (compile x.r)) x.ρ x.boot))
def relayCall (x : BindInlet) : Config := .call x.relay x.authored
  (.arg (.var 1) x.pScope x.tail)
def relayBodyAt (x : BindInlet) : Config := .eval relayBody x.relayScope x.tail
def ready (x : BindInlet) : Config := .call x.left x.authored x.saved
def intoChild (x : BindInlet) : Config := .eval (compile x.r) (extend x.authored x.ρ) x.saved

theorem toPacked (x : BindInlet) : Span x.start 11 x.packed :=
    .cons .app <|
      .cons .app <|
        .cons .lam <|
          .cons .arg <|
            .cons .app <|
              .cons .lam <|
                .cons .arg <|
                .cons .lam <|
                .cons .fn <|
                .cons .beta <|
                .cons .lam <|
    .nil

set_option maxHeartbeats 1500000 in
theorem toRelay (x : BindInlet) : Span x.packed 35 x.relayCall :=
    .cons .fn <|
      .cons .beta <|
        .cons .lam <|
          .cons .arg <|
            .cons .lam <|
              .cons .fn <|
                .cons .beta <|
                .cons .lam <|
                .cons .arg <|
                .cons .var <|
                .cons .fn <|
                .cons .beta <|
                .cons .lam <|
                .cons .arg <|
                .cons .var <|
                .cons .fn <|
                .cons .beta <|
                .cons .app <|
                .cons .app <|
                .cons .var <|
                .cons .arg <|
                .cons .var <|
                .cons .fn <|
                .cons .beta <|
                .cons .lam <|
                .cons .arg <|
                .cons .lam <|
                .cons .fn <|
                .cons .beta <|
                .cons .app <|
                .cons .app <|
                .cons .var <|
                .cons .arg <|
                .cons .var <|
                .cons .fn <|
    .nil

theorem enterRelay (x : BindInlet) : Span x.relayCall 6 x.relayBodyAt :=
    .cons .beta <|
      .cons .lam <|
        .cons .arg <|
          .cons .var <|
            .cons .fn <|
              .cons .beta <|
    .nil

theorem nextCall (x : BindInlet) : Span x.relayBodyAt 7 x.ready :=
    .cons .app <|
      .cons .app <|
        .cons .app <|
          .cons .var <|
            .cons .arg <|
              .cons .var <|
                .cons .fn <|
    .nil

theorem originalChild (x : BindInlet) : Span x.start 60 x.intoChild :=
  x.toPacked.append (x.toRelay.append (x.enterRelay.append
    (x.nextCall.append (.cons .beta .nil))))

theorem preserved (x : BindInlet) :
    x.relayScope 0 = x.cache ∧ x.relayScope 1 = x.authored ∧ x.relayScope 2 = x.accept :=
  ⟨rfl,rfl,rfl⟩

def negative (m : E) (ρ caller : Locals) (q i j : Nat) (k : Stack) : BindInlet :=
  ⟨m, .call (q+1) 0, ρ, caller, i, j, k⟩

theorem negativeActualReceiver (m : E) (ρ caller : Locals) (q i j : Nat) (k : Stack) :
    let x := negative m ρ caller q i j k
    Span x.start 65 (.call (ρ q) x.authored x.saved) := by
  let x := negative m ρ caller q i j k
  have d := directCall (extend x.authored ρ) (q+1) 0 x.saved
  exact x.originalChild.append d
end BindInlet

theorem cutPrep {g : Stream} {ρ : Env} {c m : E} {v : Data} {p : List Mark}
    (h : Actual g (.run m (extend (.clos c ρ) ρ)) v p) :
    Actual g (.run (.bind (.lam c) m) ρ) v (.tick::.tick::p) :=
  .bind .lam h

theorem negativeRelease {g : Stream} {ρ : Env} {m : E} {i : Nat} {v : Data} {p : List Mark}
    (h : Actual g (.invoke (ρ i) (.clos m ρ)) v p) :
    Actual g (.run (.bind (.lam m) (.call (i+1) 0)) ρ) v (.tick::.tick::.tick::p) :=
  .bind .lam (.call h)

def implicationBody (f : Nat) (r : E) : E := .bind (.call (f+1) 0) r

theorem implicationActualReceiver {g : Stream} {ρ : Env} {f : Nat} {r : E}
    {x y z : Data} {p q : List Mark}
    (argument : Actual g (.invoke (ρ f) x) y p)
    (rest : Actual g (.run r (extend y (extend x ρ))) z q) :
    Actual g (.invoke (.clos (implicationBody f r) ρ) x) z (.tick::.tick::.tick::(p++q)) :=
  .beta (.bind (.call argument) rest)

#print axioms BindInlet.originalChild
#print axioms BindInlet.negativeActualReceiver
#print axioms cutPrep
#print axioms negativeRelease
#print axioms implicationActualReceiver

namespace SourceDescriptor
open Z3Source
open Aperture.Tier.Source
local infixr:67 " +: " => Frame.push

variable {c : Ctx} {L K : List Fm} {a b : Fm}

def cut (d : Proof c L (a::K)) (e : Proof c (a::L) K)
    (Δ : Frame c) (l : Ls Δ L) (k : Rs Δ K)
    (ρ caller : Locals) (i j : Nat) (tail : Stack) : BindInlet :=
  ⟨e.term (ty a +: Δ) (.add 0 rfl (l.up _)) (k.up _),
    d.term (dual a +: Δ) (l.up _) (.add 0 rfl (k.up _)),
    ρ, caller, i, j, tail⟩

theorem cutStart (d : Proof c L (a::K)) (e : Proof c (a::L) K)
    (Δ : Frame c) (l : Ls Δ L) (k : Rs Δ K)
    (ρ caller : Locals) (i j : Nat) (tail : Stack) :
    let x := cut d e Δ l k ρ caller i j tail
    x.start = .eval (compile ((Aperture.Tier.Source.cut d e).term Δ l k)) ρ x.boot := rfl

def negative (d : Proof c (a::L) K) (Δ : Frame c) (l : Ls Δ L) (k : Rs Δ (.neg a::K))
    (ρ caller : Locals) (i j : Nat) (tail : Stack) : BindInlet :=
  BindInlet.negative (d.term (ty a +: Δ) (.add 0 rfl (l.up _)) (k.tail.up _))
    ρ caller k.top i j tail

theorem negativeStart (d : Proof c (a::L) K)
    (Δ : Frame c) (l : Ls Δ L) (k : Rs Δ (.neg a::K))
    (ρ caller : Locals) (i j : Nat) (tail : Stack) :
    let x := negative d Δ l k ρ caller i j tail
    x.start = .eval (compile ((negR d).term Δ l k)) ρ x.boot := rfl

theorem negativeLeft (d : Proof c L (a::K)) (Δ : Frame c)
    (l : Ls Δ (.neg a::L)) (k : Rs Δ K) :
    (negL d).term Δ l k = d.term Δ l.tail (.add l.top l.typed k) := rfl

def implication (d : Proof c L (a::K)) (e : Proof c (b::L) K)
    (Δ : Frame c) (l : Ls Δ (.imp a b::L)) (k : Rs Δ K)
    (ρ caller : Locals) (i j : Nat) (tail : Stack) : BindInlet :=
  ⟨implicationBody l.top
      (e.term (ty b +: ty a +: Δ) (.add 0 rfl ((l.tail.up _).up _)) ((k.up _).up _)),
    d.term (dual a +: Δ) (l.tail.up _) (.add 0 rfl (k.up _)),
    ρ, caller, i, j, tail⟩

theorem implicationStart (d : Proof c L (a::K)) (e : Proof c (b::L) K)
    (Δ : Frame c) (l : Ls Δ (.imp a b::L)) (k : Rs Δ K)
    (ρ caller : Locals) (i j : Nat) (tail : Stack) :
    let x := implication d e Δ l k ρ caller i j tail
    x.start = .eval (compile ((impL d e).term Δ l k)) ρ x.boot := rfl

end SourceDescriptor
#print axioms SourceDescriptor.cutStart
#print axioms SourceDescriptor.negativeStart
#print axioms SourceDescriptor.negativeLeft
#print axioms SourceDescriptor.implicationStart

end Aperture.Pure.Oracle.EagerLocalSchedule
