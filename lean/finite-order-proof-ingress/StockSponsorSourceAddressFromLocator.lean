import StockSponsorSourceRoofData
import StockSponsorTheoryLeafPR

/-! Erase only the auxiliary nominal roof counter after a verified
original source path computation, keeping authored Pf, Ctx and Scope. -/
set_option autoImplicit false
set_option warningAsError true
namespace StockSponsorSourceAddressFromLocator
open StockSponsor.Static
open StockSponsorSourceRoofStep (State)
open Aperture.Bridge (PR test)
open Aperture.Code

def address (x : State) : Address := (x.1,x.2.1,x.2.2.1)

def addressRep : Rep (code : State → Nat) address :=
  let r := Rep.ofInput (id : State → State)
  r.first.pair (r.second.first.pair r.second.second.first)

def extract (lookup : PR 2) : PR 2 :=
  let w := two lookup (.proj 0) (.proj 1)
  chooseZero w .zero (inc (one addressRep.out.pr (one pred w)))

theorem exact (lookup : PR 2) {r p : Nat} {x : State}
    (h : test lookup r p = code x+1) :
    test (extract lookup) r p = code (address x)+1 := by
  unfold test extract
  simp only [runChoose,runOne,runTwo,runInc,runPred,PR.eval]
  change (if test lookup r p = 0 then 0 else unary addressRep.out.pr (test lookup r p-1)+1) = _
  rw [h,ite_eq_right (Nat.succ_ne_zero _),Nat.add_sub_cancel,addressRep.out.run]

#print axioms exact
end StockSponsorSourceAddressFromLocator
