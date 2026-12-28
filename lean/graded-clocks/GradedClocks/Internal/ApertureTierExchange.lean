import GradedClocks.Internal.ApertureTierColumns

/-! Full positive equality substitution, at every set sort. The
    equality of two sets is treated as two implications at each
    argument, never as an equality of interpretation functions. -/

namespace Aperture.Tier.Source.Exchange
open Pure.Oracle Descent
open Aperture.Pure (extend)
open Native.Ask (Check)
open Z3Source
local infixr:67 " +: " => Frame.push

variable {c : Ctx} {e a b u w : Fm} {i j : Nat} {g : Stream} {R : PRel}
  {v : Assignment} {ρ : Pure.Oracle.Env} {Δ : Frame c}

variable {d : Ctx} {l r : Rename}

def eqLow (h : Link d c e l r) (hd : d.allows .real = true)
    (hi : i < d.depth .real) (hj : j < d.depth .real) :
    Change c e (equation .nat (l 0 i) (l 0 j)) (equation .nat (r 0 i) (r 0 j)) := by
  have hs := inner hd
  have hc := h.allow _ hs
  have hp := h.under .nat hs
  have ht : NumTm.wf (c.push .nat) (.var 0) = true := by
    rw [NumTm.wf,deeper hc,ite_eq_left rfl]
    exact Bool.and_eq_true_iff.mpr ⟨by
      unfold Ctx.allows; rw [Ctx.push_length]; exact hc, decide_eq_true (Nat.succ_pos _)⟩
  have eq : (d.push .nat).depth .real = d.depth .real := by
    rw [deeper hs,ite_eq_right (by intro k; cases k)]
  have a' := lowAt (c := c.push .nat) (hp.col .nat i (eq ▸ hi)) (.var 0) ht
  have b' := lowAt (c := c.push .nat) (hp.col .nat j (eq ▸ hj)) (.var 0) ht
  exact all (c := c) (e := e) .nat hc (iff a' b')

abbrev across (t : SortTy) (i j : Nat) :=
  Fm.all (.set t) ((member t 0 i).iff (member t 0 j))

theorem acrossTy (t : SortTy) (i j : Nat) :
    ty (equation (.set t) i j) = ty (across t i j) := by
  rw [equationTy]
  change _ = allT t.level (biT (ty (member t 0 i)) (ty (member t 0 j)))
  rw [memberTy,memberTy]; rfl

theorem actual (t : SortTy) (i : Nat) (v : Assignment) (X : Family t.level) :
    sem g R (member t 0 i) (v.set t.level X) = v.sets (t.level+1) i X := by
  rw [memberSem]
  simp only [Assignment.set,dite_eq_right (Nat.ne_of_lt (Nat.lt_succ_self t.level)),
    dite_true]
  rfl

theorem acrossSem (g R v) (t : SortTy) (i j : Nat) :
    sem g R (equation (.set t) i j) v = sem g R (across t i j) v := by
  rw [equationSem]
  change Every g R t.level (fun X => Bi g R (v.sets (t.level+1) i X)
      (v.sets (t.level+1) j X)) =
    Every g R t.level (fun X =>
      Bi g R (sem g R (member t 0 i) (v.set t.level X)) (sem g R (member t 0 j) (v.set t.level X)))
  apply congrArg (Every g R t.level)
  funext X
  rw [actual,actual]

def asEq (t : SortTy) {x y : Nat} (p : To c e (across t i j) (across t x y)) :
    To c e (equation (.set t) i j) (equation (.set t) x y) where
  term := p.term
  typed := by
    intro Δ f z he hz
    rw [acrossTy] at hz ⊢
    exact p.typed Δ f z he hz
  sound := by
    intro Δ f z g R v ρ ok he hz
    rw [acrossSem] at hz ⊢
    exact p.sound Δ f z g R v ρ ok he hz

def eqHigh (t : SortTy) (h : Link d c e l r) (hd : d.allows (.set (.set t)) = true)
    (hi : i < d.depth (.set (.set t))) (hj : j < d.depth (.set (.set t))) :
    Change c e
      (equation (.set t) (l (t.level+1) i) (l (t.level+1) j))
      (equation (.set t) (r (t.level+1) i) (r (t.level+1) j)) := by
  have hs := inner hd
  have hc := h.allow _ hs
  have hp := h.under (.set t) hs
  have hb : (c.push (.set t)).allows (.set (.set t)) = true := by
    unfold Ctx.allows; rw [Ctx.push_length]; exact h.allow _ hd
  have eq : (d.push (.set t)).depth (.set (.set t)) = d.depth (.set (.set t)) := by
    rw [deeper hs]
    exact ite_eq_right (fun q => (Nat.ne_of_lt (Nat.lt_succ_self t.level))
      (congrArg SortTy.level (SortTy.set.inj q.symm)))
  have ok : 0 < (c.push (.set t)).depth (.set t) := by
    rw [deeper hc,ite_eq_left rfl]; exact Nat.succ_pos _
  have a' := higherAt t hb (same ok) (hp.col (.set t) i (eq ▸ hi))
  have b' := higherAt t hb (same ok) (hp.col (.set t) j (eq ▸ hj))
  have offset (m : Rename) :
      Over m (.set t) (SortTy.set t).level = m (t.level+1) :=
    ite_eq_right (Nat.ne_of_lt (Nat.lt_succ_self t.level))
  rw [offset,offset] at a' b'
  have p := all (c := c) (e := e) (.set t) hc (iff a' b')
  exact (asEq t p.1,asEq t p.2)

def equality (h : Link d c e l r) (s : SortTy) (x y : Tm) (hw : (Fm.eq s x y).wf d = true) :
    Change c e (act l (.eq s x y)) (act r (.eq s x y)) := by
  obtain ⟨left,hy⟩ := Bool.and_eq_true_iff.mp hw
  obtain ⟨allow,hx⟩ := Bool.and_eq_true_iff.mp left
  cases s with
  | nat =>
    obtain ⟨m,rfl,_⟩ := numericCell _ x hx
    obtain ⟨n,rfl,_⟩ := numericCell _ y hy
    exact keep c e (.eqN m n)
  | set t =>
    obtain ⟨i,rfl,hi⟩ := namedCell _ _ x hx
    obtain ⟨j,rfl,hj⟩ := namedCell _ _ y hy
    cases t with
    | nat => exact eqLow h allow hi hj
    | set t => exact eqHigh t h allow hi hj

def mem (h : Link d c e l r) (s : SortTy) (x y : Tm) (hw : (Fm.mem s x y).wf d = true) :
    Change c e (act l (.mem s x y)) (act r (.mem s x y)) := by
  obtain ⟨left,hy⟩ := Bool.and_eq_true_iff.mp hw
  obtain ⟨allow,hx⟩ := Bool.and_eq_true_iff.mp left
  obtain ⟨j,rfl,hj⟩ := namedCell _ _ y hy
  cases s with
  | nat =>
    obtain ⟨t,rfl,ht⟩ := numericCell _ x hx
    rw [h.number] at ht
    exact lowAt (c := c) (h.col .nat j hj) t ht
  | set t =>
    obtain ⟨i,rfl,hi⟩ := namedCell _ _ x hx
    exact higherAt t (h.allow _ allow) (h.col t i hi) (h.col (.set t) j hj)

def change {d c : Ctx} {e : Fm} {l r : Rename} (h : Link d c e l r) :
    (a : Fm) → a.wf d = true → Change c e (act l a) (act r a)
  | .bot, _ => keep _ _ .bot
  | .eq s x y, hw => equality h s x y hw
  | .mem s x y, hw => mem h s x y hw
  | .neg x, hw => neg (change h x hw)
  | .imp x y, hw => imp (change h x (Bool.and_eq_true_iff.mp hw).1)
    (change h y (Bool.and_eq_true_iff.mp hw).2)
  | .and x y, hw => «and» (change h x (Bool.and_eq_true_iff.mp hw).1)
    (change h y (Bool.and_eq_true_iff.mp hw).2)
  | .or x y, hw => «or» (change h x (Bool.and_eq_true_iff.mp hw).1)
    (change h y (Bool.and_eq_true_iff.mp hw).2)
  | .all t x, hw =>
    let ok := (Bool.and_eq_true_iff.mp hw)
    all (c := c) (e := e) t (h.allow t ok.1)
      (change (h.under t ok.1) x ok.2)
  | .ex t x, hw =>
    let ok := (Bool.and_eq_true_iff.mp hw)
    ex (c := c) (e := e) t (h.allow t ok.1)
      (change (h.under t ok.1) x ok.2)

def set (c : Ctx) (t : SortTy) (x y : Tm) (a : Fm) :
    Needs c (.eqSubst (.set t) x y a) := by
  intro h
  obtain ⟨m,ha⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨n,hy⟩ := Bool.and_eq_true_iff.mp m
  obtain ⟨allow,hx⟩ := Bool.and_eq_true_iff.mp n
  obtain ⟨i,rfl,hi⟩ := namedCell _ _ x hx
  obtain ⟨j,rfl,hj⟩ := namedCell _ _ y hy
  erw [plugged t a 0 i,plugged t a 0 j]
  exact proof (change (forSet t allow hi hj) a ha).1

end Aperture.Tier.Source.Exchange
