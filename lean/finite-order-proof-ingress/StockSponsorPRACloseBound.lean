import StockSponsorPRAFromTree
import SourceProofTransport.Sponsor.StockSponsorBounded

/-! Arbitrary-model simulation of the actual larger-budget closeBound
compiler. A successful lower rank run is padded only after the historical
machine has genuinely emptied its stack, so the return bytes are exact. -/
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace StockSponsor.PRA
open Aperture.PRA
open Aperture.Bridge (PR)
open StockSponsor.Static (Clause Calc closeBound period tick)
open StockIndexedUnifiedPRScaffold (iteratePR)
variable {M : Type} [Ops M] [Model M]

theorem closeBound_eval {X Y : Type} {u t v : X → Nat} {src B : Y → Nat}
    (f : Clause u (StockSponsor.Static.Below u t v) v) (root : Y → X)
    (seed : Calc src (fun a => u (root a))) (height : Calc src B)
    (ok : ∀ a, t (root a) ≤ B a) (w : M) :
    at1 (closeBound f root seed height ok).pr w =
      G (run (tick f.entry f.turn) (at1 (period f.bound) (S (at1 height.pr w)))
        (launchM f.entry (at1 seed.pr w) Z)) := by
  unfold at1 closeBound launchM stateM pushM
  rw [rightE,twoE,iteratePR_eq_run,oneE,incE,pairE,consCodeE,
    oneE,constant_eval,lit_zero] <;> rfl

theorem close_le_padding (entry turn : PR 1) (b : Nat) (h : PR 1) (x B : M)
    (bound : at1 h x ≤ₚ B) (done : Terminates entry turn b h x) :
    run (tick entry turn) (at1 (period b) (S B)) (launchM entry x Z) =
      stateM Z (closeVal entry turn b h x) := by
  let lo := at1 (period b) (S (at1 h x))
  let hi := at1 (period b) (S B)
  let init := launchM entry x Z
  let step := tick entry turn
  have le : lo ≤ₚ hi := periodM_mono b (leSucc bound)
  have el : run step lo init = stateM Z (closeVal entry turn b h x) := by
    change F (run step lo init) = Z at done
    change run step lo init = pairN Z (G (run step lo init))
    rw [← done,StockPairRaw.pair_eta]
  have stop : at1 step (stateM Z (closeVal entry turn b h x)) =
      stateM Z (closeVal entry turn b h x) := tick_idle .. 
  change run step hi init = _
  rw [← invSub lo hi le,run_add,el,run_idle step stop]

theorem closeBound_post {X Y : Type} {u t v : X → Nat} {src B : Y → Nat}
    (f : Clause u (StockSponsor.Static.Below u t v) v) (root : Y → X)
    (seed : Calc src (fun a => u (root a))) (height : Calc src B)
    (ok : ∀ a, t (root a) ≤ B a)
    (h : PR 1) (w : M) (Q : M → Prop)
    (boundM : at1 h (at1 seed.pr w) ≤ₚ at1 height.pr w)
    (done : Terminates f.entry f.turn f.bound h (at1 seed.pr w))
    (post : Q (closeVal f.entry f.turn f.bound h (at1 seed.pr w))) :
    Q (at1 (closeBound f root seed height ok).pr w) := by
  rw [closeBound_eval,close_le_padding _ _ _ _ _ _ boundM done,stateM,sndPair]
  exact post

#print axioms closeBound_eval
#print axioms close_le_padding
#print axioms closeBound_post
end StockSponsor.PRA
