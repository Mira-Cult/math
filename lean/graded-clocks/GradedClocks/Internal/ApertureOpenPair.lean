import GradedClocks.Internal.ApertureOpenIntro

/-! Church encodings of conjunction and disjunction share the actual
answer predicate, including callers that never resume a callback. -/
namespace Aperture.Bridge.OpenLK
open Pure.Oracle Descent
open Aperture.Pure (extend)
open Arith (N)
open Counter (Comp Arr)
open Syntax (Proper)
open Positive (fn jt andT Both J PRel)
open Z3Source
local infixr:67 " +: " => Frame.push

variable {m : Language} {L K : List Fm} {a b : Fm}

def andL1 (b : Fm) (d : Proof m (a::L) K) : Proof m (.and a b::L) K where
  term := fun Δ l k => Reflect.openBoth l.top
    (d.term (m.ty b +: m.ty a +: Δ) (.add 1 rfl ((l.tail.up _).up _)) ((k.up _).up _))
  typed := fun Δ l k => Reflect.openTyped (a := m.ty a) (b := m.ty b) l.typed
    (d.typed (m.ty b +: m.ty a +: Δ) (.add 1 rfl ((l.tail.up _).up _)) ((k.up _).up _))
  sound := by
    intro Δ l k g R w ρ ok hl hk
    refine Reflect.openSound (P := m.sem w g R a) (Q := m.sem w g R b) (Ports.good hl) ?_
    intro x y hx hy
    exact d.sound (m.ty b +: m.ty a +: Δ) (.add 1 rfl ((l.tail.up _).up _)) ((k.up _).up _)
      g R w (extend y (extend x ρ)) (pushReady (pushReady ok _ _) _ _)
      ⟨hx,Ports.later (Ports.later (Ports.rest hl) _ _) _ _⟩ (Ports.later (Ports.later hk _ _) _ _)

def andL2 (a : Fm) (d : Proof m (b::L) K) : Proof m (.and a b::L) K where
  term := fun Δ l k => Reflect.openBoth l.top
    (d.term (m.ty b +: m.ty a +: Δ) (.add 0 rfl ((l.tail.up _).up _)) ((k.up _).up _))
  typed := fun Δ l k => Reflect.openTyped (a := m.ty a) (b := m.ty b) l.typed
    (d.typed (m.ty b +: m.ty a +: Δ) (.add 0 rfl ((l.tail.up _).up _)) ((k.up _).up _))
  sound := by
    intro Δ l k g R w ρ ok hl hk
    refine Reflect.openSound (P := m.sem w g R a) (Q := m.sem w g R b) (Ports.good hl) ?_
    intro x y hx hy
    exact d.sound (m.ty b +: m.ty a +: Δ) (.add 0 rfl ((l.tail.up _).up _)) ((k.up _).up _)
      g R w (extend y (extend x ρ)) (pushReady (pushReady ok _ _) _ _)
      ⟨hy,Ports.later (Ports.later (Ports.rest hl) _ _) _ _⟩ (Ports.later (Ports.later hk _ _) _ _)

def andR (d : Proof m L (a::K)) (e : Proof m L (b::K)) : Proof m L (.and a b::K) where
  term := fun Δ l k => .bind
    (.lam (.bind (.lam (.bind (.lam (Positive.pairBody 1 0)) (.call (k.top+3) 0)))
      (e.term (m.dual b +: m.ty a +: Δ) ((l.up _).up _) (.add 0 rfl ((k.tail.up _).up _)))))
    (d.term (m.dual a +: Δ) (l.up _) (.add 0 rfl (k.tail.up _)))
  typed := fun Δ l k => .bind
    (.lam (.bind (.lam (.bind (Positive.pairTyped (a := m.ty a) (b := m.ty b) rfl rfl)
      (.call (a := m.ty (.and a b)) k.typed rfl)))
      (e.typed (m.dual b +: m.ty a +: Δ) ((l.up _).up _) (.add 0 rfl ((k.tail.up _).up _)))))
    (d.typed (m.dual a +: Δ) (l.up _) (.add 0 rfl (k.tail.up _)))
  sound := by
    intro Δ l k g R w ρ ok hl hk
    let next := E.bind (.lam (Positive.pairBody 1 0)) (.call (k.top+3) 0)
    let body := E.bind (.lam next)
      (e.term (m.dual b +: m.ty a +: Δ) ((l.up _).up _) (.add 0 rfl ((k.tail.up _).up _)))
    have left : m.neg w g R a (.clos body ρ) := by
      intro x hx
      have right : m.neg w g R b (.clos next (extend x ρ)) := by
        intro y hy
        have pair : m.sem w g R (.and a b) (.clos (Positive.pairBody 1 0) (extend y (extend x ρ))) :=
          Positive.pairProof (P := m.sem w g R a) (Q := m.sem w g R b)
            (ρ := extend y (extend x ρ)) (i := 1) (j := 0) hx hy
        obtain ⟨z,hz,valid⟩ := Ports.good hk _ pair
        exact ⟨z,.beta (.bind .lam (.call hz)),valid⟩
      obtain ⟨z,hz,valid⟩ := e.sound (m.dual b +: m.ty a +: Δ) ((l.up _).up _)
        (.add 0 rfl ((k.tail.up _).up _)) g R w (extend (.clos next (extend x ρ)) (extend x ρ))
        (pushReady (pushReady ok _ _) _ _) (Ports.later (Ports.later hl _ _) _ _)
        ⟨right,Ports.later (Ports.later (Ports.rest hk) _ _) _ _⟩
      exact ⟨z,.beta (.bind .lam hz),valid⟩
    obtain ⟨z,hz,valid⟩ := d.sound (m.dual a +: Δ) (l.up _) (.add 0 rfl (k.tail.up _))
      g R w (extend (.clos body ρ) ρ) (pushReady ok _ _) (Ports.later hl _ _)
      ⟨left,Ports.later (Ports.rest hk) _ _⟩
    exact ⟨z,.bind .lam hz,valid⟩

def orL (d : Proof m (a::L) K) (e : Proof m (b::L) K) : Proof m (.or a b::L) K where
  term := fun Δ l k => .bind
    (.lam (d.term (m.ty a +: Δ) (.add 0 rfl (l.tail.up _)) (k.up _)))
    (.bind (.lam (e.term (m.ty b +: m.dual a +: Δ) (.add 0 rfl ((l.tail.up _).up _)) ((k.up _).up _)))
      (.bind (.call (l.top+2) 1) (.call 0 1)))
  typed := fun Δ l k => .bind
    (.lam (d.typed (m.ty a +: Δ) (.add 0 rfl (l.tail.up _)) (k.up _)))
    (.bind (.lam (e.typed (m.ty b +: m.dual a +: Δ) (.add 0 rfl ((l.tail.up _).up _)) ((k.up _).up _)))
      (.bind (.call (a := m.dual a) (b := fn (m.dual b) N) l.typed rfl)
        (.call (a := m.dual b) rfl rfl)))
  sound := by
    intro Δ l k g R w ρ ok hl hk
    let u := d.term (m.ty a +: Δ) (.add 0 rfl (l.tail.up _)) (k.up _)
    let v := e.term (m.ty b +: m.dual a +: Δ) (.add 0 rfl ((l.tail.up _).up _)) ((k.up _).up _)
    let h := Data.clos u ρ
    have left : m.neg w g R a h := by
      intro x hx
      obtain ⟨z,hz,valid⟩ := d.sound (m.ty a +: Δ) (.add 0 rfl (l.tail.up _)) (k.up _)
        g R w (extend x ρ) (pushReady ok _ _) ⟨hx,Ports.later (Ports.rest hl) _ _⟩
        (Ports.later hk _ _)
      exact ⟨z,.beta hz,valid⟩
    have right : m.neg w g R b (.clos v (extend h ρ)) := by
      intro y hy
      obtain ⟨z,hz,valid⟩ := e.sound (m.ty b +: m.dual a +: Δ)
        (.add 0 rfl ((l.tail.up _).up _)) ((k.up _).up _) g R w (extend y (extend h ρ))
        (pushReady (pushReady ok _ _) _ _)
        ⟨hy,Ports.later (Ports.later (Ports.rest hl) _ _) _ _⟩ (Ports.later (Ports.later hk _ _) _ _)
      exact ⟨z,.beta hz,valid⟩
    obtain ⟨f,hf,good⟩ := Ports.good hl _ left
    obtain ⟨z,hz,valid⟩ := good _ right
    exact ⟨z,.bind .lam (.bind .lam (.bind (.call hf) (.call hz))),valid⟩

def orR1 (b : Fm) (d : Proof m L (a::K)) : Proof m L (.or a b::K) where
  term := fun Δ l k => .bind
    (.lam (.bind (.lam (.lam (.call 1 2))) (.call (k.top+2) 0)))
    (d.term (m.dual a +: Δ) (l.up _) (.add 0 rfl (k.tail.up _)))
  typed := fun Δ l k => .bind
    (.lam (.bind (a := disT (m.ty a) (m.ty b)) (.lam (.lam (.call (a := m.ty a) rfl rfl)))
      (.call (a := m.ty (.or a b)) k.typed rfl)))
    (d.typed (m.dual a +: Δ) (l.up _) (.add 0 rfl (k.tail.up _)))
  sound := by
    intro Δ l k g R w ρ ok hl hk
    let body := E.bind (.lam (.lam (.call 1 2))) (.call (k.top+2) 0)
    have next : m.neg w g R a (.clos body ρ) := by
      intro x hx
      have inj : m.sem w g R (.or a b) (.clos (.lam (.call 1 2)) (extend x ρ)) := by
        intro f hf
        refine ⟨_,.beta .lam,?_⟩
        intro t ht
        obtain ⟨z,hz,valid⟩ := hf _ hx
        exact ⟨z,.beta (.call hz),valid⟩
      obtain ⟨z,hz,valid⟩ := Ports.good hk _ inj
      exact ⟨z,.beta (.bind .lam (.call hz)),valid⟩
    obtain ⟨z,hz,valid⟩ := d.sound (m.dual a +: Δ) (l.up _) (.add 0 rfl (k.tail.up _))
      g R w (extend (.clos body ρ) ρ) (pushReady ok _ _) (Ports.later hl _ _)
      ⟨next,Ports.later (Ports.rest hk) _ _⟩
    exact ⟨z,.bind .lam hz,valid⟩

def orR2 (a : Fm) (d : Proof m L (b::K)) : Proof m L (.or a b::K) where
  term := fun Δ l k => .bind
    (.lam (.bind (.lam (.lam (.call 0 2))) (.call (k.top+2) 0)))
    (d.term (m.dual b +: Δ) (l.up _) (.add 0 rfl (k.tail.up _)))
  typed := fun Δ l k => .bind
    (.lam (.bind (a := disT (m.ty a) (m.ty b)) (.lam (.lam (.call (a := m.ty b) rfl rfl)))
      (.call (a := m.ty (.or a b)) k.typed rfl)))
    (d.typed (m.dual b +: Δ) (l.up _) (.add 0 rfl (k.tail.up _)))
  sound := by
    intro Δ l k g R w ρ ok hl hk
    let body := E.bind (.lam (.lam (.call 0 2))) (.call (k.top+2) 0)
    have next : m.neg w g R b (.clos body ρ) := by
      intro x hx
      have inj : m.sem w g R (.or a b) (.clos (.lam (.call 0 2)) (extend x ρ)) := by
        intro f hf
        refine ⟨_,.beta .lam,?_⟩
        intro t ht
        obtain ⟨z,hz,valid⟩ := ht _ hx
        exact ⟨z,.beta (.call hz),valid⟩
      obtain ⟨z,hz,valid⟩ := Ports.good hk _ inj
      exact ⟨z,.beta (.bind .lam (.call hz)),valid⟩
    obtain ⟨z,hz,valid⟩ := d.sound (m.dual b +: Δ) (l.up _) (.add 0 rfl (k.tail.up _))
      g R w (extend (.clos body ρ) ρ) (pushReady ok _ _) (Ports.later hl _ _)
      ⟨next,Ports.later (Ports.rest hk) _ _⟩
    exact ⟨z,.bind .lam hz,valid⟩

end Aperture.Bridge.OpenLK
