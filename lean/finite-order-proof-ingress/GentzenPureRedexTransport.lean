import SourceProofTransport.Calculus.GentzenTypedRedexEnvelope
import GentzenCostWriter
import GentzenCostQuotePR

namespace Aperture.Gentzen.TypedRedexEnvelope.PureTransport
open Aperture.Pure (T S Value Locals Head)
open Aperture.Pure.Oracle.EagerPairIngress (HeadSpan QuietValue sourceCeiling iterateNat expandOne growth)
open Aperture.Pure.Oracle.EagerPairIngress.CostWriter
open Aperture.Pure.Oracle.EagerPairIngress.CostQuotePR (sizeQuote sizeQuoteEval)
open Aperture.Bridge (test)
variable {Γ Δ : List Ty} {a : Ty}

def erase : {Γ : List Ty} → {a : Ty} → Expr Γ a → T
  | _,_,.var (i:=i) _ => .var i
  | _,_,.inert _ => .z
  | _,_,.lam u => .lam (erase u)
  | _,_,.app f x => .app (erase f) (erase x)

theorem renErase {r : Nat → Nat} (h : Ren Γ Δ r) (t : Expr Γ a) :
    erase (t.ren h) = Aperture.Pure.ren r (erase t) := by
  induction t generalizing Δ r with
  | var h => rfl
  | inert _ => rfl
  | lam u ih => exact congrArg T.lam (ih h.lift)
  | app f x ih jh => simp only [Expr.ren,erase,Aperture.Pure.ren,ih h,jh h]

def Agrees (σ : Env Γ Δ) (τ : Aperture.Pure.Env) :=
  ∀ {i : Nat} {a : Ty} (h : Γ[i]? = some a), erase (σ h) = τ i

theorem Agrees.lift {σ : Env Γ Δ} {τ : Aperture.Pure.Env} (g : Agrees σ τ) :
    Agrees (Env.lift (a:=a) σ) (Aperture.Pure.up τ) := by
  intro i a' h
  cases i with
  | zero => rfl
  | succ j =>
    let sh : Ren Δ (a::Δ) Nat.succ := fun e => e
    change erase ((σ (i:=j) h).ren sh) = Aperture.Pure.shift (τ j)
    rw [renErase sh,g h]
    rfl

theorem subErase (t : Expr Γ a) {σ : Env Γ Δ} {τ : Aperture.Pure.Env} (g : Agrees σ τ) :
    erase (t.sub σ) = Aperture.Pure.sub τ (erase t) := by
  induction t generalizing Δ τ with
  | var h => exact g h
  | inert _ => rfl
  | lam u ih => exact congrArg T.lam (ih g.lift)
  | app f x ih jh => simp only [Expr.sub,erase,Aperture.Pure.sub,ih g,jh g]

theorem singleAgrees (x : Expr Γ a) :
    Agrees (single x) (Aperture.Pure.extend (erase x) T.var) := by
  intro i v h
  cases i with
  | zero =>
    have eq : a=v := Option.some.inj h
    cases eq
    rfl
  | succ j => rfl

inductive BetaT : T → T → Prop where
  | root {b v} : BetaT (.app (.lam b) v) (Aperture.Pure.plug b v)
  | left {f g x} : BetaT f g → BetaT (.app f x) (.app g x)
  | right {f u v} : BetaT u v → BetaT (.app f u) (.app f v)
  | lam {u v} : BetaT u v → BetaT (.lam u) (.lam v)
  | q {u v} : BetaT u v → BetaT (.q u) (.q v)

inductive Many : T → T → Prop where
  | nil {x : T} : Many x x
  | cons {x y w : T} : BetaT x y → Many y w → Many x w

theorem headBeta {x y : T} (h : Head x y) : BetaT x y := by
  induction h with
  | beta => exact .root
  | left _ ih => exact .left ih

theorem headsMany {x y : T} {n : Nat} (h : HeadSpan x n y) : Many x y := by
  induction h with
  | nil => exact .nil
  | cons s _ ih => exact .cons (headBeta s) ih

theorem plugBeta (h : Hole Γ a Δ b) {x y : Expr Γ a} (d : BetaT (erase x) (erase y)) :
    BetaT (erase (h.plug x)) (erase (h.plug y)) := by
  induction h with
  | here => exact d
  | lam _ ih => exact .lam ih
  | appL _ _ ih => exact .left ih
  | appR _ _ ih => exact .right ih

theorem eraseBeta {x y : Expr Γ a} (h : Beta x y) : BetaT (erase x) (erase y) := by
  cases h with
  | step q m v =>
    apply plugBeta q
    rw [subErase m (singleAgrees v)]
    exact .root

theorem eraseSteps {x y : Expr Γ a} {n : Nat} (h : Steps x n y) : Many (erase x) (erase y) := by
  induction h with
  | nil => exact .nil
  | cons r _ ih => exact .cons (eraseBeta r) ih

def NotLambda : T → Prop
  | .lam _ => False
  | _ => True

def Normal : T → Prop
  | .var _ | .z => True
  | .lam b | .q b => Normal b
  | .app f x => NotLambda f ∧ Normal f ∧ Normal x

theorem headNormal {t : Expr Γ a} (h : t.headSmall 1) : NotLambda (erase t) := by
  cases t with
  | lam u =>
    simp only [Expr.headSmall, Ty.depth] at h
    exact Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ h)
  | _ => exact True.intro

theorem eraseNormal {t : Expr Γ a} (h : t.safe 1) : Normal (erase t) := by
  induction t with
  | var _ | inert _ => exact True.intro
  | lam _ ih => exact ih h
  | app f x ih jh => exact ⟨headNormal h.1,ih h.2.1,jh h.2.2⟩

theorem Normal.noStep {x y : T} (p : BetaT x y) (h : Normal x) : False := by
  induction p with
  | root => exact h.1
  | left _ ih => exact ih h.2.1
  | right _ ih => exact ih h.2.2
  | lam _ ih | q _ ih => exact ih h

theorem Normal.fixed {x y : T} (p : Many x y) (h : Normal x) : y=x := by
  cases p with
  | nil => rfl
  | cons step _ => exact False.elim (h.noStep step)

def ChurchRosser : Prop :=
  ∀ {a b c : T}, Many a b → Many a c → ∃ t, Many b t ∧ Many c t

theorem sameNormal (cr : ChurchRosser) {a b c : T}
    (lb : Many a b) (lc : Many a c) (nb : Normal b) (nc : Normal c) :
    b=c := by
  obtain ⟨t,l,r⟩ := cr lb lc
  exact (nb.fixed l).symm.trans (nc.fixed r)

def tSize : T → Nat
  | .var _ | .z => 1
  | .lam b | .q b => tSize b + 1
  | .app f a => tSize f + tSize a + 1

theorem eraseSize (t : Expr Γ a) : tSize (erase t) = t.size := by
  induction t <;> simp_all [erase,tSize,Expr.size]

theorem unaryNormal (p c n : Nat) : Normal (Aperture.Pure.power (.var p) (.var c) n) := by
  induction n with
  | zero => exact True.intro
  | succ n ih => exact ⟨True.intro,True.intro,ih⟩

theorem unarySize (p c n : Nat) : tSize (Aperture.Pure.power (.var p) (.var c) n) = 2*n+1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Aperture.Pure.power,tSize,ih]
    omega

theorem envelopeIsQuote (d n : Nat) : envelope d n = sourceCeiling d n := by
  have h : ∀ f k a, it f k a = iterateNat f k a := by
    intro f k a
    induction k with
    | zero => rfl
    | succ k ih => exact congrArg f ih
  unfold envelope sourceCeiling
  rw [h]
  congr 1
  funext i
  unfold H growth
  exact h G i i

/-- The concrete simply typed writer syntax is attached by the ordinary
static type-decoration. In this theorem Church-Rosser is a separate
independent premise, not a termination oracle. -/
theorem actualBound (cr : ChurchRosser)
    {m ρ v n} (run : QuietValue m ρ v n)
    (p c D N : Nat) (t : Expr Γ a)
    (typed : erase t = writer m (encode (.var p) ∘ ρ) (.var p) (.lam (.lam (.var 0))) (.var c))
    (depth : t.maxType ≤ D) (size : t.size ≤ N) :
    n ≤ sourceCeiling D N := by
  obtain ⟨length,u,normalizing,normalized,small⟩ := normalFromTypeDepth t depth
  obtain ⟨heads,k⟩ := closedCounter run (.var p) (.var c)
  have emitted : Many (erase t) (Aperture.Pure.power (.var p) (.var c) n) :=
    by rw [typed]; exact headsMany k
  have eq := sameNormal cr (eraseSteps normalizing) emitted (eraseNormal normalized) (unaryNormal p c n)
  have exactN : u.size = 2*n+1 :=
    (eraseSize u).symm.trans ((congrArg tSize eq).trans (unarySize p c n))
  calc
    n ≤ u.size := by omega
    _ ≤ envelope D t.size := small
    _ ≤ envelope D N := it_monotone Hmono D size
    _ = sourceCeiling D N := envelopeIsQuote D N

theorem conditionalPRBound (cr : ChurchRosser)
    {m ρ v n} (run : QuietValue m ρ v n) (p c μ L : Nat) (t : Expr Γ a)
    (typed : erase t = writer m (encode (.var p) ∘ ρ) (.var p) (.lam (.lam (.var 0))) (.var c))
    (depth : t.maxType ≤ 4*μ+8) (size : t.size ≤ 4*32^L) :
    n ≤ test sizeQuote μ L := by
  rw [sizeQuoteEval]
  exact actualBound cr run p c _ _ t typed depth size

#print axioms eraseBeta
#print axioms eraseNormal
#print axioms actualBound
#print axioms conditionalPRBound
end Aperture.Gentzen.TypedRedexEnvelope.PureTransport
