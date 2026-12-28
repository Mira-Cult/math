import GradedClocks.Internal.ApertureTierComprehension
import GradedClocks.Internal.ApertureTierFamilyGuard
import GradedClocks.Internal.ApertureTierSetRules
import GradedClocks.Internal.ApertureTierFold
import ArithmeticCalculus.Embedding
import ArithmeticCalculus.Scope

/-! Open derivations for every finite source context. The grade ceiling
is calculated from the original length, not from a semantic proof or
evaluation. The empty-context specialization produces the checked term
for the conclusion itself, uniformly in the chosen answer predicate. -/
namespace Aperture.Tier.Source
open Z3Source Pure.Oracle Descent
open Aperture.Pure (extend)
open Native.Ask (Check)
local infixr:67 " +: " => Frame.push

theorem inScope {c : Ctx} {b : Fm} (h : ∃ a L K, Occurs c (a::L) (b::K)) : b.wf c = true := by
  obtain ⟨a,L,K,p,h⟩ := h
  have ok := OpenWf.checked h
  exact (Bool.and_eq_true_iff.mp ((Bool.and_eq_true _ _).mp ok).2).1

def actions (c : Ctx) : Pieces c where
  head b h := stable numeric c b (inScope h)
  allL
    | .nat => numAllL c
    | .set t => setAllL c t
  exR
    | .nat => numExR c
    | .set t => setExR c t
  allR
    | .nat => numAllR c
    | .set t => setAllR numeric c t
  exL
    | .nat => numExL c
    | .set t => setExL c t
  comp := Comprehension.create c (Exchange.guard c)
  ext := ext c
  ind := induction c
  eqRefl := reflexive c
  eqSubst
    | .nat => numericTransport c
    | .set t => Exchange.set c t
  pa := pa c

def kit (n : Nat) : Kit n := fun c _ => actions c

def derive (c : Ctx) (p : Pf) {q : Seq} (h : infer c p = some q) :
    Proof c q.ant q.suc :=
  fold c p (supply (kit c.length) c rfl p) h

structure Closed (n : Nat) (a : Fm) where
  term : E
  typed : Check (n-2) [] term (ty a)
  simple : Native.Ask.simple typed = true
  sound : ∀ g R v ρ, Comp g (sem g R a v) (.run term ρ)

def close (n : Nat) (p : Pf) (a : Fm) (h : infer (Ctx.empty n) p = some ⟨[],[a]⟩) :
    Closed n a :=
  let Δ := Frame.start n
  let ok := OpenWf.checked h
  let valid : a.wf (Ctx.empty n) = true :=
    (Bool.and_eq_true_iff.mp ((Bool.and_eq_true _ _).mp ok).2).1
  let s := stable numeric _ a valid
  let d := derive _ _ h
  let cert : Tame.Check (n-2) [] (realize s d Δ .nil .nil) (ty a) := by
    have e : grade (Ctx.empty n) = n-2 := by simp [grade,Ctx.empty]
    rw [← e]
    exact realizeTyped s d Δ .nil .nil
  { term := realize s d Δ .nil .nil
    typed := cert.typing
    simple := cert.safe
    sound := fun g R v ρ =>
      realizeSound s d Δ .nil .nil g R v ρ (readyStart n) trivial trivial }

end Aperture.Tier.Source
