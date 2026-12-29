import SourceProofTransport.Lazy.StockLazyDemand
import SourceProofTransport.Indexed.StockIndexedLazyNoninterference
set_option autoImplicit false

/-! A source-only provider admission before material demand. Offered
metadata is not executable. A separately rooted actual demand must agree
before the chosen registered provider is looked up. -/
namespace StockIndexedCutTree.Full.Graft.LazyProviderGate

open StockTheoryLeafEnvelope (Root Request Reply Kit construct)
open StockIndexedCutTree (Frame)
open StockLazyShellLocal (Handle Leaf)
open StockLazyRun (Reached track QuietWork)
open LazyCustody (Live)

structure Lease where
  run : Nat
  generation : Nat
  provider : Nat
  deriving DecidableEq, Repr

/-- Only declarative identity, not a Kit or supplied proof. -/
structure Offer where
  lease : Lease
  declaration : Request
  deriving DecidableEq

structure Admitted {R : Root} {k : Nat} {F : Frame} (h : Handle R k F) (wanted : Lease) where
  leaf : Leaf h
  supplied : Offer
  issuedBy : supplied.lease = wanted
  exactRequest : supplied.declaration = leaf.request

/-- No function capable of invoking a provider is an input. Prevents
accidental foreign registration at earlier authored source occurrence. -/
def preflight {R : Root} {k : Nat} {F : Frame} (h : Handle R k F)
    (wanted : Lease) (offered : Offer) : Option (Admitted h wanted) := do
  let leaf ← Leaf.prepare h
  if eqLease : offered.lease = wanted then
    if eqReq : offered.declaration = leaf.request then
      some ⟨leaf,offered,eqLease,eqReq⟩
    else none
  else none

theorem preflight_exact {R : Root} {k : Nat} {F : Frame} (h : Handle R k F)
    (wanted : Lease) (offered : Offer) (leaf : Leaf h)
    (planned : Leaf.prepare h = some leaf) :
    (preflight h wanted offered).isSome = true ↔
      offered.lease = wanted ∧ offered.declaration = leaf.request := by
  unfold preflight
  rw [planned]
  by_cases hl : offered.lease = wanted
  · by_cases hr : offered.declaration = leaf.request <;> simp [hl,hr]
  · simp [hl]

theorem preflight_wrong_source {R : Root} {k : Nat} {F : Frame} (h : Handle R k F)
    (wanted : Lease) (offered : Offer) (leaf : Leaf h)
    (planned : Leaf.prepare h = some leaf)
    (sourceWrong : offered.declaration.sourcePath ≠ leaf.request.sourcePath) :
    preflight h wanted offered = none := by
  have e : offered.declaration ≠ leaf.request := fun eq => sourceWrong (congrArg Request.sourcePath eq)
  unfold preflight
  rw [planned]
  by_cases h : offered.lease = wanted <;> simp [h,e]

abbrev Registry := Lease → Option Kit

/-- This also records the fixed schedule and actual controller run.
It is distinct from the lease and immutable source header. -/
structure Seen {R : Root} {k : Nat} (hk : 1 < k) (want : Bool) (fuel : Nat)
    (launch : Live R k) where
  reached : Reached R k
  actual : track hk want fuel launch = some reached

def issueSelected {R : Root} {k : Nat} {F : Frame} {h : Handle R k F}
    {want : Lease} {hk : 1 < k} {right : Bool} {fuel : Nat} {launch : Live R k}
    (prepared : Admitted h want) (here : Seen hk right fuel launch) (registry : Registry) :
    Option Reply := do
  let d := here.reached.held
  if d.leaf.request = prepared.leaf.request then
    let provider ← registry want
    construct d.leaf.seal provider
  else none

theorem issue_disagrees {R : Root} {k : Nat} {F : Frame} {h : Handle R k F}
    {want : Lease} {hk : 1 < k} {right : Bool} {fuel : Nat} {launch : Live R k}
    (p : Admitted h want) (here : Seen hk right fuel launch)
    (conflict : here.reached.held.leaf.request ≠ p.leaf.request) (providers : Registry) :
    issueSelected p here providers = none := by simp [issueSelected,conflict]

theorem onlyRegisteredSlot {R : Root} {k : Nat} {F : Frame} {h : Handle R k F}
    {want : Lease} {hk : 1 < k} {right : Bool} {fuel : Nat} {launch : Live R k}
    (p : Admitted h want) (here : Seen hk right fuel launch) (a b : Registry)
    (slot : a want = b want) : issueSelected p here a = issueSelected p here b := by
  unfold issueSelected
  rw [slot]

/-- Same provider may appear for multiple leaves, but a booking is not
copied by proof equality. No demand and no authorization lookup can be
made from a pure preflight refusal. -/
def run {R : Root} {k : Nat} {F : Frame} {h : Handle R k F}
    (want : Lease) (offer : Offer) (hk : 1 < k) (right : Bool) (fuel : Nat)
    (launch : Live R k) (registry : Registry) : Option Reply := do
  let expected ← preflight h want offer
  match e : track hk right fuel launch with
  | none => none
  | some observed => issueSelected expected ⟨observed,e⟩ registry

theorem run_early_refusal {R : Root} {k : Nat} {F : Frame} {h : Handle R k F}
    (want : Lease) (offer : Offer) (hk : 1 < k) (right : Bool) (fuel : Nat)
    (launch : Live R k) (registry : Registry) (early : preflight h want offer = none) :
    run (h:=h) want offer hk right fuel launch registry = none := by simp [run,early]


namespace Smoke
open StockLazyShellLocal.Smoke (andRoot andH andActual leftHeld leftBooked)
open LazyView.Fixture (choose)

def wanted : Lease := ⟨7,12,1⟩
def leftOffer : Offer := ⟨wanted,leftBooked.request⟩

def rightOffer : Option Offer := do
  let ⟨_,v⟩ ← choose true andActual
  let leaf ← Leaf.prepare v.h
  return ⟨wanted,leaf.request⟩

theorem genuineBeforeDemand : (preflight leftHeld wanted leftOffer).isSome = true := rfl

theorem unrelatedEqualTarget :
    rightOffer.map (fun v => v.declaration.target) = some leftOffer.declaration.target ∧
    (rightOffer.bind (preflight leftHeld wanted)).isSome = false := ⟨rfl,rfl⟩

theorem wrongProviderBeforeDemand :
    (preflight leftHeld wanted ⟨⟨7,12,2⟩,leftBooked.request⟩).isSome = false := rfl

theorem currentDemandStillNecessary (kit : Registry) :
    (run (h:=leftHeld) wanted leftOffer (by decide) true 6
      ⟨_,StockLazyRun.start andH⟩ kit).isSome = false := by
  change (Option.none : Option Reply).isSome = false
  rfl

#print axioms genuineBeforeDemand
#print axioms unrelatedEqualTarget
#print axioms currentDemandStillNecessary
end Smoke
#print axioms preflight_exact
#print axioms preflight_wrong_source
#print axioms onlyRegisteredSlot
#print axioms run_early_refusal
end StockIndexedCutTree.Full.Graft.LazyProviderGate

