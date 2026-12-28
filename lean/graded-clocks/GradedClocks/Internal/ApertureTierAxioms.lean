import GradedClocks.Internal.ApertureTierPair
import GradedClocks.Internal.ApertureTierNumeric
import GradedClocks.Internal.ApertureTierStabilize

/-! All PA leaves, arbitrary-formula induction, equality reflexivity,
numerical substitution, and extensionality at each finite grade.
Extensionality returns the proof of the very pointwise equivalence. -/
namespace Aperture.Tier.Source
open Z3Source Pure.Oracle Descent
open Aperture.Pure (extend)
open Tame (Check)
local infixr:67 " +: " => Frame.push
open Num (tySub tyNext semAt semNext)
variable {r : Nat} {c : Ctx} {g : Stream} {R : PRel}

def offer (c : Ctx) (a : Fm) (u : E) (ht : ∀ Γ, Check (grade c) Γ u (ty a))
    (hs : ∀ g R v ρ, Comp g (sem g R a v) (.run u ρ)) : Proof c [] [a] where
  term := fun _ _ k => .bind u (.call (k.top+1) 0)
  typed := by
    intro Δ _ k
    have f := k.typed
    unfold dual at f
    exact .bind (ht _) (.call (a := ty a) f rfl)
  sound := by
    intro Δ _ k g R v ρ _ _ hk
    obtain ⟨x,hx,good⟩ := hs g R v ρ
    have f := Ports.good hk
    unfold neg at f
    obtain ⟨z,hz,valid⟩ := f x good
    exact ⟨z,.bind hx (.call hz),valid⟩

def yes : E := .lam (.bind .zero (.call 1 0))
def yesTyped (Γ) : Check r Γ yes (jt N) :=
  .lam (.bind .zero (.call (a := N) rfl rfl))

theorem yesSound (g R) (x : Nat) (ρ) : Comp g (Atom g R x x) (.run yes ρ) := by
  refine ⟨_,.lam,?_⟩
  intro k hk
  obtain ⟨z,hz,ok⟩ := hk (.num 0) ⟨rfl,rfl⟩
  exact ⟨z,.beta (.bind .zero (.call hz)),ok⟩

def equalN (c : Ctx) (t : NumTm) : Proof c [] [.eqN t t] :=
  offer _ _ yes yesTyped (fun g R v ρ => yesSound g R (num v.nums t) ρ)

def axiomTerm : PAAxiom → E
  | .succNeZero => .lam (.lam (.bind (.lam (.ret 0)) (.call 1 0)))
  | .succInj => .lam (.lam (.lam (.ret 0)))
  | .addZero | .mulZero => .lam yes
  | .addSucc | .mulSucc => .lam (.lam yes)

def axiomTyped (ax : PAAxiom) (Γ) : Check r Γ (axiomTerm ax) (ty ax.formula) := by
  cases ax with
  | succNeZero =>
    exact .lam (.lam (.bind (a := fn N N) (.lam (.ret rfl)) (.call (a := fn N N) rfl rfl)))
  | succInj => exact .lam (.lam (.lam (.ret rfl)))
  | addZero | mulZero => exact .lam (yesTyped _)
  | addSucc | mulSucc => exact .lam (.lam (yesTyped _))

theorem axiomSound (ax : PAAxiom) (g R v ρ) :
    Comp g (sem g R ax.formula v) (.run (axiomTerm ax) ρ) := by
  cases ax with
  | succNeZero =>
    refine ⟨_,.lam,?_⟩
    intro i
    refine ⟨_,.beta .lam,?_⟩
    intro x hx
    obtain ⟨z,hz,ok⟩ := hx (.clos (.ret 0) (extend x (extend (.num i) ρ)))
      (fun _ h => False.elim (Nat.succ_ne_zero i h.2))
    exact ⟨z,.beta (.bind .lam (.call hz)),ok⟩
  | succInj =>
    refine ⟨_,.lam,?_⟩
    intro i
    refine ⟨_,.beta .lam,?_⟩
    intro j
    refine ⟨_,.beta .lam,?_⟩
    intro x hx
    refine ⟨_,.beta .ret,?_⟩
    intro k hk
    exact hx k (fun d hd => hk d ⟨hd.1,Nat.succ.inj hd.2⟩)
  | addZero | mulZero =>
    refine ⟨_,.lam,?_⟩
    intro i
    first
    | obtain ⟨x,h,ok⟩ := yesSound g R i (extend (.num i) ρ)
      exact ⟨x,.beta h,ok⟩
    | obtain ⟨x,h,ok⟩ := yesSound g R 0 (extend (.num i) ρ)
      exact ⟨x,.beta h,ok⟩
  | addSucc | mulSucc =>
    refine ⟨_,.lam,?_⟩
    intro i
    refine ⟨_,.beta .lam,?_⟩
    intro j
    first
    | obtain ⟨x,h,ok⟩ := yesSound g R (i+j+1) (extend (.num j) (extend (.num i) ρ))
      exact ⟨x,.beta h,ok⟩
    | obtain ⟨x,h,ok⟩ := yesSound g R (i*j+i) (extend (.num j) (extend (.num i) ρ))
      exact ⟨x,.beta h,ok⟩

def pa (c : Ctx) (ax : PAAxiom) : Needs c (.pa ax) :=
  fun _ => offer c _ (axiomTerm ax) (axiomTyped ax) (axiomSound ax)

def inductionTerm : E := .lam (.lam (.lam (.recN 2 1 0)))

def inductionTyped (a : Fm) (Γ) :
    Check r Γ inductionTerm (ty (indFormula a)) := by
  simp only [indFormula,ty,tySub,tyNext,universalT]
  exact .lam (.lam (.lam (.recN rfl rfl rfl)))

theorem iterates {P : Nat → PRel} {z h} (hz : P 0 z)
    (hh : All g (fun i => Arr g (P i) (P (i+1))) h) (n : Nat) :
    Comp g (P n) (.iter z h n) := by
  induction n with
  | zero => exact ⟨_,.base,hz⟩
  | succ i ih =>
    obtain ⟨x,hx,ok⟩ := ih
    obtain ⟨f,hf,good⟩ := hh i
    obtain ⟨y,hy,valid⟩ := good x ok
    exact ⟨y,.step hx (.advance hf hy),valid⟩

theorem inductionSound (a : Fm) (g R v ρ) :
    Comp g (sem g R (indFormula a) v) (.run inductionTerm ρ) := by
  refine ⟨_,.lam,?_⟩
  intro z hz
  rw [semAt] at hz
  refine ⟨_,.beta .lam,?_⟩
  intro h hh
  have method : All g (fun i => Arr g (sem g R a (v.num i)) (sem g R a (v.num (i+1)))) h := by
    intro i
    dsimp only
    rw [← semNext]
    exact hh i
  refine ⟨_,.beta .lam,?_⟩
  intro n
  obtain ⟨x,hx,ok⟩ := iterates (P := fun i => sem g R a (v.num i)) hz method n
  exact ⟨x,.beta (.recN rfl hx),ok⟩

def induction (c : Ctx) (a : Fm) : Needs c (.ind a) :=
  fun _ => offer c _ inductionTerm (inductionTyped a) (inductionSound a)


-- The equality premise is used under its continuation. No Boolean test
-- and no conversion of double-negated evidence to truth is required.
def moveN (c : Ctx) (x y : NumTm) (a : Fm) :
    Proof c [.eqN x y, a.subst .nat 0 (.num x)] [a.subst .nat 0 (.num y)] where
  term := fun _ l k => .bind (.lam (.call (k.top+1) (l.tail.top+1))) (.call (l.top+1) 0)
  typed := by
    intro Δ l k
    have t := l.tail.typed
    have f := k.typed
    unfold dual at f
    rw [tySub] at t f
    exact .bind (a := fn N N) (.lam (.call (a := ty a) f t))
      (.call (a := fn N N) l.typed rfl)
  sound := by
    intro Δ l k g R v ρ _ hl hk
    let u := E.call (k.top+1) (l.tail.top+1)
    have h : Atom g R (num v.nums x) (num v.nums y) (ρ l.top) :=
      Ports.good hl
    have get := Ports.good (Ports.rest hl)
    have send := Ports.good hk
    unfold neg at send
    unfold pos at get
    rw [semAt] at get send
    have next : Arr g (fun d => d = .num 0 ∧ num v.nums x = num v.nums y)
        R (.clos u ρ) := by
      intro d hd
      rw [hd.2] at get
      obtain ⟨z,hz,ok⟩ := send _ get
      exact ⟨z,.beta (.call hz),ok⟩
    obtain ⟨z,hz,ok⟩ := h _ next
    exact ⟨z,.bind .lam (.call hz),ok⟩

def numericTransport (c : Ctx) (x y : Tm) (a : Fm) : Needs c (.eqSubst .nat x y a) := by
  intro h
  simp only [Bool.and_eq_true,Tm.has,decide_eq_true_eq] at h
  have hx := h.1.1.2.2
  have hy := h.1.2.2
  cases x <;> cases y <;> first | contradiction | exact moveN c _ _ a

def twins : E := .bind (.lam (.ret 0)) (.lam (AndIntro.pairBody 0 0))

def twinsTyped (a : Ty) (Γ) : Check r Γ twins (biT a a) :=
  .bind (a := fn a a) (.lam (.ret rfl)) (AndIntro.pairTyped rfl rfl)

theorem twinsSound (g R P ρ) : Comp g (Bi g R P P) (.run twins ρ) := by
  have h : Arr g P P (.clos (.ret 0) ρ) := fun x hx => ⟨x,.beta .ret,hx⟩
  exact ⟨_,.bind .lam .lam,AndIntro.pairProof h h⟩


def equalX (c : Ctx) (i : Nat) : Proof c [] [equation .nat i i] :=
  offer c _ (.lam twins) (fun _ => .lam (twinsTyped _ _)) (by
    intro g R v ρ
    refine ⟨_,.lam,?_⟩
    intro n
    obtain ⟨x,h,ok⟩ := twinsSound g R (v.sets 0 i n) (extend (.num n) ρ)
    exact ⟨x,.beta h,ok⟩)

def equalF (c : Ctx) (t : SortTy) (i : Nat) :
    Proof c [] [equation (.set t) i i] :=
  offer c _ (.lam (.lam twins)) (by
    intro Γ
    rw [equationTy]
    exact .gen trivial (.lam (.lam (twinsTyped _ _)))) (by
    intro g R v ρ
    rw [equationSem]
    refine ⟨_,.lam,?_⟩
    intro X u hu
    refine ⟨_,.beta .lam,?_⟩
    intro d hd
    obtain ⟨x,h,ok⟩ := twinsSound g R (v.sets (t.level+1) i X) (extend d (extend u ρ))
    exact ⟨x,.beta h,ok⟩)

def reflexive (c : Ctx) (s : SortTy) (t : Tm) : Needs c (.eqRefl s t) := by
  intro ok
  simp only [Bool.and_eq_true,Tm.has,decide_eq_true_eq] at ok
  have e := ok.2.2
  subst s
  match t with
  | .num t => exact equalN c t
  | .setVar .nat i => exact equalX c i
  | .setVar (.set u) i => exact equalF c u i

def extBody (t : SortTy) := Fm.all t
  (.iff (.mem t (Tm.var0 t) (.setVar t 1)) (.mem t (Tm.var0 t) (.setVar t 0)))

theorem extTy (t : SortTy) : ty (extBody t) = ty (equation t 1 0) := by
  rw [equationTy]
  cases t with
  | nat => rfl
  | set u =>
    change allT u.level (biT (ty (member u 0 1)) (ty (member u 0 0))) = _
    rw [memberTy,memberTy]
    rfl

theorem extSem (g R v) (t : SortTy) :
    sem g R (extBody t) v = sem g R (equation t 1 0) v := by
  rw [equationSem]
  cases t with
  | nat => rfl
  | set u =>
    change Every g R u.level (fun X =>
        Bi g R (sem g R (member u 0 1) (v.set u.level X))
          (sem g R (member u 0 0) (v.set u.level X))) =
      Every g R u.level (fun X =>
        Bi g R (v.sets (u.level+1) 1 X) (v.sets (u.level+1) 0 X))
    apply congrArg (Every g R u.level)
    funext X
    simp only [memberSem,Assignment.set,dite_true,extend,
      dite_eq_right (Nat.ne_of_lt (Nat.lt_succ_self _))]

def mirror : E := .lam (.lam (.lam (.lam (.lam (.ret 0)))))

def ext (c : Ctx) (t : SortTy) : Needs c (.ext t) :=
  fun _ => offer c _ mirror
    (by
      intro Γ
      change Check (grade c) Γ mirror
        (allT t.level (allT t.level (fn (ty (extBody t)) (ty (equation t 1 0)))))
      rw [extTy]
      exact .gen trivial (.lam (.lam (.gen trivial (.lam (.lam (.lam (.ret rfl))))))))
    (by
      intro g R v ρ
      refine ⟨_,.lam,?_⟩
      intro X u hu
      refine ⟨_,.beta .lam,?_⟩
      intro d hd
      refine ⟨_,.beta .lam,?_⟩
      intro Y w hw
      refine ⟨_,.beta .lam,?_⟩
      intro e he
      refine ⟨_,.beta .lam,?_⟩
      intro z hz
      refine ⟨_,.beta .ret,?_⟩
      exact (extSem g R ((v.set t.level X).set t.level Y) t) ▸ hz)

end Aperture.Tier.Source
