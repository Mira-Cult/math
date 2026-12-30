import OriginalSeedRecoder.Transport.ModelQuotePlan
import OriginalSeedRecoder.Transport.SourceMatch
import OriginalSeedRecoder.Transport.SourceReplay
import OriginalSeedRecoder.Transport.SourcePacketCode
import OriginalSeedRecoder.Transport.PortEnv

/-! Analytical invariant of the second pass, fully reified.  The eight fields
    are grade, budget, interpretation, ghost context, value context, numeric
    slots, assumption slots, and continuation slots, in this order. -/
namespace Aperture.PRA.Finite.Expr.Plain
open Bridge Code Rows
open Aperture.PRA.Finite.Printer
open Exec (eqv eqvLit litEq Select eqvHit eqvMiss)
open BoolCode (both either)
variable {M : Type} [Ops M] [Model M]

open Checker (ContextOK infer L R)
open View (Normal chScope)
open BoolCode (test le)

def requestN (v d e D g n a b : M) := pairN v (pairN d (pairN e (pairN D (pairN g (pairN n (pairN a b))))))

def readReq {α : Sort _} (f : M → M → M → M → M → M → M → M → α) (x : M) : α :=
  f (F x)
    (F (G x))
    (F (G (G x)))
    (F (G (G (G x))))
    (F (G (G (G (G x)))))
    (F (G (G (G (G (G x))))))
    (F (G (G (G (G (G (G x)))))))
    (G (G (G (G (G (G (G x)))))))

theorem readReqEq {α : Sort _} (f : M → M → M → M → M → M → M → M → α)
    (v d e D g n a b : M) :
    readReq f (requestN v d e D g n a b) = f v d e D g n a b := by
  simp only [readReq,requestN,fstPair,sndPair]

def Ready (c p v d e D g n a b : M) :=
  ContextOK c ∧ F c = S (S v) ∧ costN p ⊕ₚ lit 16 ≤ₚ d ∧
  Clean g ∧ Normal e ∧ Var g Z token ∧ Nums c e D g n ∧
  Ports Z e g (L (infer c p)) a ∧ Ports O e g (R (infer c p)) b

def readyN (c p v d e D g n a b : M) :=
  both (test (width (G c)) (F c)) (both (test (F c) (S (S v)))
    (both (le (costN p ⊕ₚ lit 16) d) (both (tidyN g)
    (both (test (chScope (raising Z Z) e) e) (both (knowsN g Z token)
    (both (numsN c e D g n) (both (portsTestN Z e g (L (infer c p)) a)
      (portsTestN O e g (R (infer c p)) b))))))))

def Done (p w v d D g n a b : M) :=
  Proves nativeB v d D g w (emitN v n a b (width g) p) bot

def Posted (c p w v d e D g n a b : M) :=
  Ready c p v d e D g n a b → Done p w v d D g n a b

def postedN (c p w v d e D g n a b : M) :=
  either (BoolCode.no (readyN c p v d e D g n a b))
    (provesN nativeB v d D g w (emitN v n a b (width g) p) bot)

def Job (c p x w : M) := readReq (Posted c p w) x

theorem jobEq (c p w v d e D g n a b : M) :
    Job c p (requestN v d e D g n a b) w ↔ Posted c p w v d e D g n a b := by
  rw [Job,readReqEq]

theorem readyIff {c p v d e D g n a b : M} :
    readyN c p v d e D g n a b = O ↔ Ready c p v d e D g n a b := by
  simp only [readyN,Ready,BoolCode.both_iff,BoolCode.test_iff,BoolCode.le_iff,
    cleanIff,varIff,numsIff,portsIff,View.Normal,ContextOK]

theorem postedIff {c p w v d e D g n a b : M} :
    postedN c p w v d e D g n a b = O ↔ Posted c p w v d e D g n a b := by
  rw [postedN,BoolCode.either_iff,BoolCode.no_iff,provesIff,Posted,Done]
  simp only [ne_eq,readyIff]
  by_cases r : readyN c p v d e D g n a b = O
  · exact ⟨fun z _ => z.resolve_left (fun f => f (readyIff.mp r)),fun z => .inr (z (readyIff.mp r))⟩
  · have nr := fun h => r (readyIff.mpr h)
    exact ⟨fun _ h => (nr h).elim,fun _ => .inl nr⟩

declare_model_quote qSourcerequestN for requestN [v, d, e, D, g, n, a, b]

declare_model_quote qSourcereadyN for readyN [c, p, v, d, e, D, g, n, a, b] unfolding [readyN, L, R, raising]

declare_model_quote qSourcepostedN for postedN [c, p, w, v, d, e, D, g, n, a, b]


#print axioms readyIff
#print axioms postedIff
end Aperture.PRA.Finite.Expr.Plain
