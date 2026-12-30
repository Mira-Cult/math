import StockPRAZeroScan
import StockPRAPaidStrip
import OriginalSeedRecoder.Arithmetic.PRAPair

/-! Conditional all-model arithmetic assembler for the actual missing
coded bad-wallet step. This result does not formalize any Stock provider,
source reflection, or typed Native image. -/
set_option autoImplicit false
set_option warningAsError true
namespace Aperture.PRA.StockWallet
open Bridge Code
open StockQuiet (ZeroLaw freeze scan paid_after_scan)
open StockPaidStrip (optional withdraw optional_some from_positive)
variable {M : Type} [Ops M] [Model M]

structure ABI where
  ok : PR 1
  charge : PR 1
  next : PR 1
  debt : PR 1
  price : PR 1
  unit : PR 1

structure StepLaw (a : ABI) : Prop where
  quiet : ZeroLaw (M:=M) a.ok a.charge a.next a.debt a.price
  paid : ∀ c : M, at1 a.ok c = O → at1 a.charge c ≠ Z →
    at1 a.ok (at1 a.next c) = O ∧
      withdraw a.unit (at1 a.charge c) (at1 a.price c) = S (at1 a.price (at1 a.next c))

def packN (c b r : M) := pairN c (pairN b r)
def cur (w : M) := F w
def bill (w : M) := F (G w)
def rem (w : M) := G (G w)

theorem readPack (c b r : M) :
    cur (packN c b r) = c ∧ bill (packN c b r) = b ∧ rem (packN c b r) = r := by
  simp [cur,bill,rem,packN,fstPair,sndPair]

def packed {k : Nat} (c b r : PR k) : PR k := pair c (pair b r)

theorem packed_eval {k : Nat} (c b r : PR k) (g : Fin k → M) :
    eval (packed c b r) g = packN (eval c g) (eval b g) (eval r g) := by
  unfold packed packN
  rw [pairE,pairE]

def findPaid (a : ABI) : PR 1 :=
  two (iterate (freeze a.charge a.next)) (inc (one a.debt (.proj 0))) (.proj 0)

theorem find_paid_eval (a : ABI) (c : M) :
    at1 (findPaid a) c = scan a.charge a.next (S (at1 a.debt c)) c := by
  unfold at1 findPaid scan run
  rw [twoE,incE,oneE,Equations.proj]
  rfl

def liveTick (a : ABI) : PR 1 :=
  let c := one first (.proj 0)
  let s := one second (.proj 0)
  let b := one first s
  let r := one second s
  let newBill := one pred (one a.unit b)
  let u := one (findPaid a) c
  chooseZero r (packed (one a.next u) newBill (one pred (one a.charge u)))
    (packed c newBill (one pred r))

theorem live_tick_eval (a : ABI) (w : M) :
    let u := scan a.charge a.next (S (at1 a.debt (cur w))) (cur w)
    at1 (liveTick a) w =
      cond (rem w)
        (packN (at1 a.next u) (P (at1 a.unit (bill w))) (P (at1 a.charge u)))
        (packN (cur w) (P (at1 a.unit (bill w))) (P (rem w))) := by
  unfold at1 liveTick
  simp only [chooseE,packed_eval,oneE,Equations.proj]
  change _ = _
  change cond (rem w) (packN (Aperture.PRA.at1 a.next (Aperture.PRA.at1 (findPaid a) (cur w)))
     (P (Aperture.PRA.at1 a.unit (bill w)))
     (P (Aperture.PRA.at1 a.charge (Aperture.PRA.at1 (findPaid a) (cur w))))) _ = _
  rw [find_paid_eval]
  rfl

def Holds (a : ABI) (w : M) :=
  at1 a.ok (cur w) = O ∧
    withdraw a.unit (rem w) (bill w) = S (at1 a.price (cur w))

theorem holdPack (a : ABI) (c b r : M) :
    Holds a (packN c b r) ↔ at1 a.ok c = O ∧ withdraw a.unit r b = S (at1 a.price c) := by
  simp [Holds,cur,bill,rem,packN,fstPair,sndPair]

theorem tick_correct (a : ABI) (law : StepLaw (M:=M) a) (w : M) (h : Holds a w) :
    Holds a (at1 (liveTick a) w) ∧
      at1 a.unit (bill w) = S (bill (at1 (liveTick a) w)) := by
  rw [live_tick_eval]
  by_cases z : rem w = Z
  · rw [z,condZ]
    let u := scan a.charge a.next (S (at1 a.debt (cur w))) (cur w)
    have pay := paid_after_scan a.ok a.charge a.next a.debt a.price law.quiet (cur w) h.1
    have target := law.paid u pay.1 pay.2.2
    have startPrice : bill w = at1 a.price (cur w) := by
      have t := h.2
      rw [z,withdraw,runZ] at t
      exact Equations.inj _ _ t
    have held : withdraw a.unit (at1 a.charge u) (bill w) = S (at1 a.price (at1 a.next u)) := by
      rw [startPrice,← pay.2.1]
      exact target.2
    have one := from_positive a.unit _ _ _ pay.2.2 held
    rw [holdPack,(readPack _ _ _).2.1]
    exact ⟨⟨target.1,one.2⟩,(pos one.1).symm⟩
  · rw [condNZ z]
    have one := from_positive a.unit _ _ _ z h.2
    rw [holdPack,(readPack _ _ _).2.1]
    exact ⟨⟨h.1,one.2⟩,(pos one.1).symm⟩

def start (a : ABI) (c : M) := packN c (at1 a.price c) Z

theorem run_live (a : ABI) (law : StepLaw (M:=M) a) (c : M) (h : at1 a.ok c = O) (i : M) :
    Holds a (run (liveTick a) i (start a c)) ∧
      withdraw a.unit i (at1 a.price c) = S (bill (run (liveTick a) i (start a c))) := by
  refine Model.induction (fun i => Holds a (run (liveTick a) i (start a c)) ∧
    withdraw a.unit i (at1 a.price c) = S (bill (run (liveTick a) i (start a c)))) ?_ ?_ ?_ i
  · unfold Holds withdraw cur bill rem run F G
    pra_matrix
  · unfold start
    rw [runZ,holdPack]
    simp only [withdraw,runZ,(readPack _ _ _).2.1]
    exact ⟨⟨h,by trivial⟩,by trivial⟩
  · intro i ih
    have step := tick_correct a law _ ih.1
    have hit := ih.2
    rw [withdraw] at hit
    unfold withdraw
    rw [runS (optional a.unit),hit,optional_some,runS (liveTick a)]
    exact step

theorem no_exhaustion (a : ABI) (law : StepLaw (M:=M) a) (c : M) (h : at1 a.ok c = O) (i : M) :
    withdraw a.unit i (at1 a.price c) ≠ Z := by
  rw [(run_live a law c h i).2]
  exact Equations.nz _

#print axioms tick_correct
#print axioms no_exhaustion
end Aperture.PRA.StockWallet
