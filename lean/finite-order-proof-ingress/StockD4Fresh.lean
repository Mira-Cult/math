import StockD4CodeHeader
import SourceProofTransport.Sponsor.StockSponsorStaticRows

/-! Concrete d4 Fresh predicate uses the current canonical ordered signed
roof and actual formula matrix. There is no accidental dependency on the
region's chosen physical slot or a final typed proof supplied as a premise. -/
set_option autoImplicit false
set_option warningAsError true
namespace Aperture.PRA.StockD4Fresh
open Bridge Code
open StockSponsor.PRA
open StockD4CodeHeader (and_eval eq_eval)
open StockIndexedUnifiedPRRawPaintRows (boundPR roofPR mapVec)
open StockIndexedUnifiedPRPaintThin (node2)
variable {M : Type} [Ops M] [Model M]

def signedRow : PR 2 := node2 19 (node2 16 .zero .zero) (.proj 0)
def roofFrame : PR 1 := two (mapVec signedRow) (.proj 0) .zero
def signedBound : PR 1 := one boundPR roofFrame
def leTest {k : Nat} (a b : PR k) : PR k := pEq (sub a b) .zero

def freshOk : PR 2 :=
  let key := PR.proj 0
  let envelope := PR.proj 1
  let n := one Code.second key
  let a := one first envelope
  let f := one Code.second envelope
  pAnd (leTest (one roofPR a) n) (leTest (one signedBound f) n)

theorem le_exact {k : Nat} (a b : PR k) (v : Fin k → M) :
    eval (leTest a b) v = O ↔ eval a v ≤ₚ eval b v := by
  rw [leTest,eq_eval,subE,Equations.zero]
  rfl

theorem model (s n a F : M) :
    at2 freshOk (pairN s n) (pairN a F) = O ↔ at1 roofPR a ≤ₚ n ∧ at1 signedBound F ≤ₚ n := by
  let v := push (pairN s n) (push (pairN a F) Fin.elim0)
  have v0 : v 0 = pairN s n := rfl
  have v1 : v 1 = pairN a F := rfl
  change eval freshOk v = O ↔ _
  unfold freshOk
  rw [and_eval,le_exact,le_exact]
  simp only [oneE,Equations.proj,v0,v1,fE,gE,fstPair,sndPair]

theorem signedBound_typed (F : RichGentzen.Br) :
    Aperture.Code.unary signedBound (StockSponsor.Static.code F) = RichGentzen.bound F := by
  let x := StockSponsor.Static.Rep.ofInput (id : RichGentzen.Br → RichGentzen.Br)
  exact x.RichGentzen_bound.out.run F

#print axioms model
#print axioms signedBound_typed
end Aperture.PRA.StockD4Fresh
