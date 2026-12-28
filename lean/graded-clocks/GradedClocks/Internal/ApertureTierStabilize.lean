import GradedClocks.Internal.ApertureTierStability

/-! Formula stability at every stock sort. The only parameters are
the ordinary number-membership and number-binder actions. -/
namespace Aperture.Tier.Source
open Z3Source Pure.Oracle Descent
open Aperture.Pure (extend)
open Native.Ask (Check)

def namedCell (c : Ctx) (t : SortTy) (x : Tm) (h : x.has c (.set t) = true) :
    { i // x = .setVar t i ∧ i < c.depth (.set t) } := by
  cases x with
  | num n => simp [Tm.has,Tm.ty] at h
  | setVar u i =>
    simp [Tm.has,Tm.ty,Tm.wf] at h
    obtain ⟨⟨_,b⟩,rfl⟩ := h
    exact ⟨i,rfl,b⟩

def numericCell (c : Ctx) (x : Tm) (h : x.has c .nat = true) :
    { t // x = .num t ∧ t.wf c = true } := by
  cases x with
  | num n =>
    simp [Tm.has,Tm.ty,Tm.wf] at h
    exact ⟨n,rfl,h⟩
  | setVar u i => simp [Tm.has,Tm.ty] at h

abbrev member (t : SortTy) (i f : Nat) :=
  Fm.mem (.set t) (.setVar t i) (.setVar (.set t) f)

abbrev equation (t : SortTy) (i l : Nat) :=
  Fm.eq (.set t) (.setVar t i) (.setVar t l)

theorem memberTy (t : SortTy) (i f : Nat) :
    ty (member t i f) = point t.level f i := by simp [ty,memTy]

theorem memberSem (g R v) (t : SortTy) (i f : Nat) :
    sem g R (member t i f) v = v.sets (t.level+1) f (v.sets t.level i) := by
  simp [sem,memSem]

theorem equationTy (t : SortTy) (i l : Nat) :
    ty (equation t i l) = eqT t.level i l := by simp [ty,eqTy]

theorem equationSem (g R v) (t : SortTy) (i l : Nat) :
    sem g R (equation t i l) v =
      EqSet g R t.level (v.sets t.level i) (v.sets t.level l) := by
  simp [sem,eqSem]

theorem inner {c : Ctx} {t} (h : c.allows (.set t) = true) : c.allows t = true := by
  have b : t.level + 1 < c.length := of_decide_eq_true h
  exact decide_eq_true (by omega)

theorem pointAt (j i f : Nat) :
    inst j 0 (Alias.long j i) (sty (point j f 0)) = sty (point j f i) := by
  rw [Alias.resolved j]
  simp only [sty,jt,fn,N,rename,point,Alias.renamed]
  simp [Alias.replace,-Nat.left_eq_add,show j ≠ j+1 by omega]

local infixr:67 " +: " => Frame.push
namespace Stabilize

def atMember (c : Ctx) (t : SortTy) (i f : Nat)
    (h : c.allows (.set (.set t)) = true)
    (hi : i < c.depth (.set t)) (hf : f < c.depth (.set (.set t))) :
    Stable c (member t i f) where
  term Δ := use (Δ.st (.set t) f) (Δ.st t i) (Δ.gd t i)
  typed Δ := by
    rw [memberTy,← pointAt]
    have p := (Δ.fields (.set t) f hf).1
    rw [SortTy.level,stNext] at p
    exact useTyped (authorized (inner h)) p (Δ.fields t i hi).1 (Δ.fields t i hi).2
  sound := by
    intro Δ g R v ρ ok
    rw [memberSem]
    have p := (ok.2 (.set t) f hf).1
    exact useSound (P := fun X => Stab g R (v.sets (t.level+1) f X))
      p (ok.2 t i hi).1 (ok.2 t i hi).2

def atMem (n : Numeric) (c : Ctx) (s : SortTy) (x y : Tm)
    (h : (Fm.mem s x y).wf c = true) : Stable c (.mem s x y) := by
  obtain ⟨hx,hy⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨allow,hx⟩ := Bool.and_eq_true_iff.mp hx
  obtain ⟨f,rfl,hf⟩ := namedCell c s y hy
  cases s with
  | nat =>
    obtain ⟨t,rfl,ht⟩ := numericCell c x hx
    exact n.mem c t f ht hf
  | set t =>
    obtain ⟨i,rfl,hi⟩ := namedCell c t x hx
    exact atMember c t i f allow hi hf

def atEqSet (c : Ctx) (t : SortTy) (i l : Nat)
    (h : c.allows (.set t) = true) : Stable c (equation t i l) := by
  cases t with
  | nat =>
    refine ⟨fun _ => step (step bottom),?_,?_⟩
    · intro Δ
      rw [equationTy]
      exact stepTyped (a := N) (b := biT (.var i) (.var l)) (stepTyped (bottomTyped _))
    · intro Δ g R v ρ _
      rw [equationSem]
      exact allSound (A := fun n => Bi g R (v.sets 0 i n) (v.sets 0 l n))
        (fun _ _ _ => negativeSound _ _ _ _)
  | set u =>
    refine ⟨fun _ => every (step bottom),?_,?_⟩
    · intro Δ
      rw [equationTy,SortTy.level,eqNext]
      exact everyTyped (authorized (inner h)) (stepTyped (bottomTyped _))
    · intro Δ g R v ρ _
      rw [equationSem]
      exact everySound (A := fun X : Family u.level =>
        Bi g R (v.sets (u.level+1) i X) (v.sets (u.level+1) l X))
        (fun _ _ _ _ _ _ _ => negativeSound _ _ _ _)

def atEq (c : Ctx) (s : SortTy) (x y : Tm) (h : (Fm.eq s x y).wf c = true) :
    Stable c (.eq s x y) := by
  obtain ⟨hx,hy⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨allow,hx⟩ := Bool.and_eq_true_iff.mp hx
  cases s with
  | nat =>
    obtain ⟨a,rfl,_⟩ := numericCell c x hx
    obtain ⟨b,rfl,_⟩ := numericCell c y hy
    exact ⟨fun _ => join,fun _ => joinTyped _ N,fun _ _ _ _ _ _ => atomSound _ _ _ _ _⟩
  | set t =>
    obtain ⟨i,rfl,_⟩ := namedCell c t x hx
    obtain ⟨l,rfl,_⟩ := namedCell c t y hy
    exact atEqSet c t i l allow


def atAll (c : Ctx) (t : SortTy) (a : Fm)
    (h : c.allows (.set t) = true) (s : Stable (c.push (.set t)) a) :
    Stable c (.all (.set t) a) where
  term Δ := every (s.term (Frame.enter t h (jt (allT t.level (ty a)) +: Δ)))
  typed := by
    intro Δ
    have e := s.typed (Frame.enter t h (jt (allT t.level (ty a)) +: Δ))
    rw [gradePush] at e
    exact everyTyped (b := ty a) (authorized h) e
  sound := by
    intro Δ g R v ρ ok
    apply everySound (A := fun X => sem g R a (v.set t.level X))
    intro k X u d _ hs hd
    exact s.sound (Frame.enter t h (jt (allT t.level (ty a)) +: Δ)) _ _ _ _
      (enterReady h (pushReady ok _ k) hs hd)

end Stabilize
open Stabilize

def stable (n : Numeric) (c : Ctx) : (a : Fm) → a.wf c = true → Stable c a
  | .bot, _ =>
    ⟨fun _ => Stabilize.bottom,fun _ => bottomTyped _,fun _ g R _ ρ _ => bottomSound g R ρ⟩
  | .eq s x y, h => atEq c s x y h
  | .mem s x y, h => atMem n c s x y h
  | .neg a, _ =>
    ⟨fun _ => Stabilize.step Stabilize.bottom,fun _ => stepTyped (a := ty a) (bottomTyped _),
      fun _ _ _ _ _ _ => negativeSound _ _ _ _⟩
  | .imp a b, h =>
    let s := stable n c b (Bool.and_eq_true_iff.mp h).2
    ⟨fun Δ => Stabilize.step (s.term (ty a +: jt (ty (.imp a b)) +: Δ)),
      fun Δ => stepTyped (a := ty a) (b := ty b)
        (s.typed (ty a +: jt (ty (.imp a b)) +: Δ)),
      fun Δ g R v _ ok => arrowSound (fun _ _ _ _ =>
        s.sound (ty a +: jt (ty (.imp a b)) +: Δ) g R v _
          (pushReady (pushReady ok _ _) _ _))⟩
  | .and a b, _ =>
    ⟨fun _ => Stabilize.step Stabilize.bottom,fun _ => stepTyped (a := fn (ty a) (dual b)) (bottomTyped _),
      fun _ _ _ _ _ _ => negativeSound _ _ _ _⟩
  | .or a b, _ =>
    ⟨fun _ => Stabilize.step (Stabilize.step Stabilize.bottom),
      fun _ => stepTyped (a := dual a) (stepTyped (a := dual b) (bottomTyped _)),
      fun _ _ _ _ _ _ => arrowSound (fun _ _ _ _ => negativeSound _ _ _ _)⟩
  | .ex t a, _ =>
    ⟨fun _ => Stabilize.step Stabilize.bottom,fun _ => stepTyped (a := universalT t (dual a)) (bottomTyped _),
      fun _ _ _ _ _ _ => negativeSound _ _ _ _⟩
  | .all .nat a, h => n.all c (Bool.and_eq_true_iff.mp h).1 a
      (stable n (c.push .nat) a (Bool.and_eq_true_iff.mp h).2)
  | .all (.set t) a, h => atAll c t a (Bool.and_eq_true_iff.mp h).1
      (stable n (c.push (.set t)) a (Bool.and_eq_true_iff.mp h).2)

end Aperture.Tier.Source
