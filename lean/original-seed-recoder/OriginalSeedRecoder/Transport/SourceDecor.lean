import OriginalSeedRecoder.Transport.ModelQuotePlan
import OriginalSeedRecoder.Transport.SourceQuote

/-! Decoration of a certificate tree. Padded ages are inherited from
    the caller, while casts preserve the age. A seal stamps the stencil
    once at global width d; it does not use the expression age. -/
namespace Aperture.PRA.Finite.Expr.Plain
open Bridge Code Rows
open Aperture.PRA.Finite.Printer
open Exec (eqv eqvLit litEq Select)
variable {M : Type} [Ops M] [Model M]

def nextAge (k n : M) := eqv k (lit 6) n (P n)
def restOf (d n k r : M) :=
  eqv k (lit 4) (cardN d r) (ticketN d (P n) r)
def dressed (d n k a b i q r : M) :=
  mark k a b i (ticketN d (P n) q) (restOf d n k r)

def toward (u : M) := pairN (F (G u)) (nextAge (kOf (head (F u))) (G (G u)))
def across (u : M) := pairN (F (G u)) (P (G (G u)))
def adorned (u : M) :=
  let h := head (F (F u))
  let e := G (F u)
  let j := dressed (F e) (G e) (kOf h) (aOf h) (bOf h) (iOf h) (qOf h) (rOf h)
  tree j (F (G u)) (G (G u))

def padding : Recursor := ⟨Z,toward sym,across sym,adorned sym⟩
def decorate (d n c : M) := padding.go c (pairN d n)

declare_model_quote qDecor for decorate [d, n, c]

declare_model_quote qNextAge for nextAge [k, n]

theorem dress (d n k a b i q r l z : M) :
    decorate d n (tree (mark k a b i q r) l z) =
      tree (dressed d n k a b i q r)
        (decorate d (nextAge k n) l) (decorate d (P n) z) := by
  rw [decorate,Recursor.fork]
  dsimp only [padding]
  simp only [adorned,toward,across,dressed,restOf,omega_quote,sym,fstPair,sndPair,tagTree,
    kOf,aOf,bOf,iOf,qOf,rOf,mark]
  rfl

#print axioms dress
end Aperture.PRA.Finite.Expr.Plain
