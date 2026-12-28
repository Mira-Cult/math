import GradedClocks.Internal.ApertureTierLK
import GradedClocks.Internal.ApertureTierStabilize

/-! The four stock LK actions at every positive sort. The set witness
is determined by the original Tm.has; the two methods are read from the
current frame, not chosen by semantic existence. -/
namespace Aperture.Tier.Source
open Z3Source Pure.Oracle Descent
open Aperture.Pure (extend)
open Native.Ask (Check)

local infixr:67 " +: " => Frame.push
variable {c : Ctx} {L K : List Fm} {a : Fm}

def specializeLeft (t : SortTy) (h : c.allows (.set t) = true)
    (i : Nat) (hi : i < c.depth (.set t))
    (p : Proof c (a.subst (.set t) 0 (.setVar t i)::L) K) :
    Proof c (.all (.set t) a :: L) K where
  term Δ l k := left l.top (Δ.st t i) (Δ.gd t i)
    (p.term (ty (a.subst (.set t) 0 (.setVar t i)) +: Δ) (.add 0 rfl (l.tail.up _)) (k.up _))
  typed Δ l k := leftTyped (i := i) (u := a) t (authorized h)
    l.typed (Δ.fields t i hi).1 (Δ.fields t i hi).2
    (p.typed (ty (a.subst (.set t) 0 (.setVar t i)) +: Δ) (.add 0 rfl (l.tail.up _)) (k.up _))
  sound := by
    intro Δ l k g R v ρ ok hl hk
    refine leftSound (i := i) (u := a) t (Ports.good hl) (ok.2 t i hi).1 (ok.2 t i hi).2 ?_
    intro x hx
    exact p.sound (ty (a.subst (.set t) 0 (.setVar t i)) +: Δ) (.add 0 rfl (l.tail.up _))
      (k.up _) g R v _ (pushReady ok _ x)
      ⟨hx,Ports.later (Ports.rest hl) _ _⟩ (Ports.later hk _ _)

def specializeRight (t : SortTy) (h : c.allows (.set t) = true)
    (i : Nat) (hi : i < c.depth (.set t))
    (p : Proof c L (a.subst (.set t) 0 (.setVar t i)::K)) :
    Proof c L (.ex (.set t) a :: K) where
  term Δ l k := .bind (right k.top (Δ.st t i) (Δ.gd t i))
    (p.term (dual (a.subst (.set t) 0 (.setVar t i)) +: Δ) (l.up _) (.add 0 rfl (k.tail.up _)))
  typed Δ l k := .bind (rightTyped (i := i) (u := a) t (authorized h)
    k.typed (Δ.fields t i hi).1 (Δ.fields t i hi).2)
    (p.typed (dual (a.subst (.set t) 0 (.setVar t i)) +: Δ) (l.up _) (.add 0 rfl (k.tail.up _)))
  sound := by
    intro Δ l k g R v ρ ok hl hk
    obtain ⟨x,hx,mx⟩ := rightSound (i := i) (u := a) (v := v) (ρ := ρ)
      (s := Δ.st t i) (d := Δ.gd t i) (f := k.top) t (Ports.good hk) (ok.2 t i hi).1 (ok.2 t i hi).2
    obtain ⟨z,hz,mz⟩ := p.sound (dual (a.subst (.set t) 0 (.setVar t i)) +: Δ)
      (l.up _) (.add 0 rfl (k.tail.up _)) g R v _ (pushReady ok _ x)
      (Ports.later hl _ _) ⟨mx,Ports.later (Ports.rest hk) _ _⟩
    exact ⟨z,.bind hx hz,mz⟩

def setAllL (c : Ctx) (t : SortTy) (a : Fm) (x : Tm) : UniversalL c (.set t) a x := by
  intro h L K _ p
  obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨i,rfl,hi⟩ := namedCell c t x r
  exact specializeLeft t (Bool.and_eq_true_iff.mp l).1 i hi p

def setExR (c : Ctx) (t : SortTy) (a : Fm) (x : Tm) : ExistsR c (.set t) a x := by
  intro h L K _ p
  obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨i,rfl,hi⟩ := namedCell c t x r
  exact specializeRight t (Bool.and_eq_true_iff.mp l).1 i hi p


def abstractRight (t : SortTy) (h : c.allows (.set t) = true)
    (s : Stable (c.push (.set t)) a)
    (p : Proof (c.push (.set t)) (L.map (next t)) (a::K.map (next t))) :
    Proof c L (.all (.set t) a :: K) where
  term Δ l k := .bind (.lam (.lam
    (realize s p (Frame.enter t h Δ) (above t h l) (below t h k.tail)))) (.call (k.top+1) 0)
  typed := by
    intro Δ l k
    have x := realizeTyped s p (Frame.enter t h Δ) (above t h l) (below t h k.tail)
    rw [gradePush] at x
    exact .bind (a := allT t.level (ty a)) (.gen trivial (.lam (.lam x)))
      (.call (a := allT t.level (ty a)) k.typed rfl)
  sound := by
    intro Δ l k g R v ρ ok hl hk
    let body := realize s p (Frame.enter t h Δ) (above t h l) (below t h k.tail)
    have valid : sem g R (.all (.set t) a) v (.clos (.lam body) ρ) := by
      intro X x hx
      refine ⟨_,.beta .lam,?_⟩
      intro y hy
      obtain ⟨z,hz,mz⟩ := realizeSound s p (Frame.enter t h Δ) (above t h l) (below t h k.tail)
        g R _ _ (enterReady h ok hx hy) (aboveReady t h X x y hl)
        (belowReady t h X x y (Ports.rest hk))
      exact ⟨z,.beta hz,mz⟩
    obtain ⟨z,hz,mz⟩ := Ports.good hk _ valid
    exact ⟨z,.bind .lam (.call hz),mz⟩

def abstractLeft (t : SortTy) (h : c.allows (.set t) = true)
    (p : Proof (c.push (.set t)) (a::L.map (next t)) (K.map (next t))) :
    Proof c (.ex (.set t) a :: L) K where
  term Δ l k := .bind (.lam (.lam (.lam (p.term (ty a +: Frame.enter t h Δ)
    (.add 0 rfl ((above t h l.tail).up _)) ((below t h k).up _))))) (.call (l.top+1) 0)
  typed := by
    intro Δ l k
    have x := p.typed (ty a +: Frame.enter t h Δ)
      (.add 0 rfl ((above t h l.tail).up _)) ((below t h k).up _)
    rw [gradePush] at x
    exact .bind (a := allT t.level (dual a)) (.gen trivial (.lam (.lam (.lam x))))
      (.call (a := allT t.level (dual a)) l.typed rfl)
  sound := by
    intro Δ l k g R v ρ ok hl hk
    let body := p.term (ty a +: Frame.enter t h Δ)
      (.add 0 rfl ((above t h l.tail).up _)) ((below t h k).up _)
    have valid : Every g R t.level (fun X => neg g R (v.set t.level X) a)
        (.clos (.lam (.lam body)) ρ) := by
      intro X x hx
      refine ⟨_,.beta .lam,?_⟩
      intro y hy
      refine ⟨_,.beta .lam,?_⟩
      intro u hu
      obtain ⟨z,hz,mz⟩ := p.sound (ty a +: Frame.enter t h Δ)
        (.add 0 rfl ((above t h l.tail).up _)) ((below t h k).up _)
        g R _ _ (pushReady (enterReady h ok hx hy) _ u)
        ⟨hu,Ports.later (aboveReady t h X x y (Ports.rest hl)) _ _⟩
        (Ports.later (belowReady t h X x y hk) _ _)
      exact ⟨z,.beta hz,mz⟩
    obtain ⟨z,hz,mz⟩ := Ports.good hl _ valid
    exact ⟨z,.bind .lam (.call hz),mz⟩

def setAllR (n : Numeric) (c : Ctx) (t : SortTy) (a : Fm) (side : Seq) :
    UniversalR c (.set t) a side := by
  intro h p
  obtain ⟨e,f⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1
  exact abstractRight t e (stable n _ a f) p

def setExL (c : Ctx) (t : SortTy) (a : Fm) (side : Seq) : ExistsL c (.set t) a side := by
  intro h p
  have e := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1
  exact abstractLeft t e p

end Aperture.Tier.Source
