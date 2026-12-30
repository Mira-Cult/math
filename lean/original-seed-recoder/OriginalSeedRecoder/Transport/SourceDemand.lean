import OriginalSeedRecoder.Transport.ModelQuotePlan
import OriginalSeedRecoder.Transport.SourceRows
import OriginalSeedRecoder.Transport.SourceDecor
import OriginalSeedRecoder.Transport.SourceSelect

/-! A changing-parameter finite check for the decoration lemma. The
    critical variables are the actual certificate, ticket age, width,
    grade, and the two contexts; all are included in the selector. -/
namespace Aperture.PRA.Finite.Expr.Plain
open Bridge Code Rows
open Aperture.PRA.Finite.Printer
open Exec (eqv eqvLit litEq Select)
variable {M : Type} [Ops M] [Model M]
open BoolCode (both either no)

def Live (B : Backend) (v d D g p t c n : M) :=
  Typed B.k d D g (ticketN d n p) t (decorate d n c) ∧ BodyOK B.w v (ticketN d n p)

def Sound (B : Backend) (v d D g p t c n : M) :=
  Has B v d D g p t c → F p ≤ₚ n → pw p ≤ₚ d → Live B v d D g p t c n

def ready (B : Backend) (c e : M) :=
  let a := G e
  Sound B (F (dOf a)) (G (dOf a)) (namesOf a) (typesOf a)
    (ticketOf a) (outOf a) c (F e)
def request (v d D g p t n : M) := pairN n (scope (pairN v d) D g p t)
def downL (c e : M) := pairN (nextAge (kOf (head c)) (F e)) (leftScope (head c) (G e))
def downR (c e : M) := pairN (P (F e)) (rightScope (head c) (G e))

theorem atRequest (B : Backend) (v d D g p t c n : M) :
    ready B c (request v d D g p t n) = Sound B v d D g p t c n := by
  simp only [ready,request,scope,dOf,namesOf,typesOf,ticketOf,outOf,fstPair,sndPair]

theorem coverRequest (e : M) :
    request (F (dOf (G e))) (G (dOf (G e))) (namesOf (G e)) (typesOf (G e))
      (ticketOf (G e)) (outOf (G e)) (F e) = e := by
  rw [request,pair_decode,showScope,pair_decode]

def impliesN (x y : M) := either (no x) y
theorem impEq {x y : M} : impliesN x y = O ↔ (x = O → y = O) := by
  rw [impliesN,BoolCode.either_iff,BoolCode.no_iff]
  constructor
  · intro h e;exact h.resolve_left (fun ne => ne e)
  · intro h;by_cases e : x = O
    · exact .inr (h e)
    · exact .inl e

declare_model_quote qImplies for impliesN [x, y]

def validates (B : Backend) (c e : M) :=
  let v := F (dOf (G e))
  let d := G (dOf (G e))
  let D := namesOf (G e)
  let g := typesOf (G e)
  let p := ticketOf (G e)
  let t := outOf (G e)
  let n := F e
  let x := ticketN d n p
  impliesN (hasN B v d D g p t c)
    (impliesN (BoolCode.le (F p) n)
      (impliesN (BoolCode.le (pw p) d)
        (both (typedN B.k d D g x t (decorate d n c)) (at1 (bodyGate B.w) (pairN v x)))))

def readyTest (B : Backend) : Test (M:=M) fun u => ready B (F u) (G u) :=
  ⟨validates B (F sym) (G sym),by
    intro u
    simp only [validates,omega_quote,sym,impEq,BoolCode.le_iff,BoolCode.both_iff,
      ready,Sound,Live,Has,Typed,BodyOK]⟩

def leftTest : Num (M:=M) fun u => downL (F u) (G u) :=
  ⟨downL (F sym) (G sym),by intro u;simp only [downL,sym,omega_quote]⟩
def rightTest : Num (M:=M) fun u => downR (F u) (G u) :=
  ⟨downR (F sym) (G sym),by intro u;simp only [downR,sym,omega_quote]⟩

#print axioms readyTest
end Aperture.PRA.Finite.Expr.Plain
