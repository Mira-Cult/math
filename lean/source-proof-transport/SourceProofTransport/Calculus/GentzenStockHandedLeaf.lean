import GradedClocks.Internal.ApertureTierFold
import GradedClocks.Internal.ApertureTierAxioms
import SourceProofTransport.Calculus.GentzenTypedEOrdinalFundamental

/-! Actual pinned Stock fold; one source-authored handed-continuation
case with a finite proof-visit quote. No arbitrary handed inference. -/
namespace Aperture.Tier.GentzenTypedECompositional.StockHanded
open Z3Source
open Aperture.Pure.Oracle (E Data Dialogue Eval Has initial)
open Aperture.Pure (extend)
open Aperture.Tier.Source (fn dual ty)
open Native.Ask (Check)

def c : Ctx := .empty 2
def zeroTm : Tm := .num .zero
def A : Fm := .eq .nat zeroTm zeroTm
abbrev P := ty A
abbrev N := Ty.ground
abbrev Oracle := fn N N

def reflex : Pf := .eqRefl .nat zeroTm
def donor : Pf := .wkL A (.unfocusR 1 (.wkR A reflex))
def recipient : Pf := .eqSubst .nat zeroTm zeroTm A
def stock : Pf := .cut A donor recipient

theorem exact_stock : infer c stock = some ⟨[A],[A]⟩ := by decide +kernel

def authoredNeeds : Source.Needs c stock :=
  ⟨Source.reflexive c .nat zeroTm,Source.numericTransport c zeroTm zeroTm A⟩

def actualCompiler : Source.Proof c [A] [A] :=
  Source.fold c stock authoredNeeds exact_stock

def gamma : Source.Frame c :=
  (((Source.Frame.start 2).push Oracle).push P).push (dual A)

def body : E := actualCompiler.term gamma (.add 1 rfl .nil) (.add 0 rfl .nil)
def handedBody : E := .call 2 3
def moveBody : E := .bind (.lam handedBody) (.call 1 0)
def observerBody : E := .bind (.lam (.ret 0)) (.call 1 0)

theorem exact_body :
    body = .bind (.lam moveBody) (.bind Source.yes (.call 1 0)) := rfl

def program : E := .bind Source.yes (.bind (.lam observerBody) body)

def typed : Check 0 [Oracle] program N :=
  .bind ((Source.yesTyped _).typing)
    (.bind (.lam (.bind (a:=Oracle) (.lam (.ret rfl)) (.call (a:=Oracle) rfl rfl)))
      ((actualCompiler.typed gamma (.add 1 rfl .nil) (.add 0 rfl .nil)).typing))

def eqCode : E := .bind .zero (.call 1 0)
def oldProof : Data := .clos eqCode initial
def keep : Data := .clos observerBody (extend oldProof initial)
def parent : Env := extend keep (extend oldProof initial)
def receiver : Data := .clos moveBody parent
def beforeOffer : Env := extend receiver parent
def offered : Data := .clos eqCode beforeOffer
def inside : Env := extend offered parent
def handed : Data := .clos handedBody inside
def originalHandlerArgument : Env := extend handed inside
def offeredProofArgument : Env := extend handed beforeOffer

theorem selected_incoming_not_captured :
    originalHandlerArgument 1 = offered ∧ originalHandlerArgument 0 = handed ∧
    (extend (.num 0) offeredProofArgument) 1 = handed ∧
    (extend (.num 0) offeredProofArgument) 2 = receiver ∧
    (extend (.num 0) (extend handed beforeOffer)) 3 = keep :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

/-- No old pool cell contains the new handed callback. In the actual
forwarded occurrence the offered proof can only find it as its argument. -/
theorem not_in_old_capture (i : Nat) : beforeOffer i ≠ handed := by
  intro e
  rcases i with _ | i
  · obtain ⟨same,_⟩ := Data.clos.inj e
    cases same
  rcases i with _ | i
  · obtain ⟨same,_⟩ := Data.clos.inj e
    cases same
  rcases i with _ | i
  · obtain ⟨same,_⟩ := Data.clos.inj e
    cases same
  rcases i with _ | i
  · cases e
  · cases e

private theorem billBindLeaf {ρ : Env} {f b : E} {v out : Data} {n q : Nat}
    (e : Bill (.run f ρ) (.leaf v) n)
    (k : Bill (.run b (extend v ρ)) (.leaf out) q) :
    Bill (.run (.bind f b) ρ) (.leaf out) (n+q+1) := by
  refine Bill.bind (k:=fun _ => .leaf out) e ?_
  intro y h
  cases h
  exact k

def observerEnv : Env := extend oldProof (extend oldProof initial)
def readZero : Data := .clos (.ret 0) observerEnv

theorem actual_old_consumer_bill : Bill (.invoke keep oldProof) (.leaf (.num 0)) 10 := by
  have step : Bill (.run (.call 1 0) (extend (.num 0) (extend readZero initial))) (.leaf (.num 0)) 3 :=
    .call (.beta .ret)
  have old : Bill (.invoke oldProof readZero) (.leaf (.num 0)) 6 :=
    .beta (billBindLeaf .zero step)
  exact .beta (billBindLeaf (v:=readZero) .lam
    (Bill.call (ρ:=extend readZero observerEnv) (i:=1) (j:=0) old))

theorem actual_handed_bill : Bill (.invoke handed (.num 0)) (.leaf (.num 0)) 12 :=
  .beta (.call actual_old_consumer_bill)

theorem offered_consumes_actual_new :
    Bill (.invoke offered handed) (.leaf (.num 0)) 16 := by
  have step : Bill (.run (.call 1 0) (extend (.num 0) offeredProofArgument))
      (.leaf (.num 0)) 13 := .call actual_handed_bill
  exact .beta (billBindLeaf .zero step)

theorem actual_total_cost : Bill (.run program initial) (.leaf (.num 0)) 29 := by
  have doMove : Bill (.invoke receiver offered) (.leaf (.num 0)) 20 :=
    .beta (billBindLeaf (v:=handed) .lam
      (Bill.call (ρ:=originalHandlerArgument) (i:=1) (j:=0) offered_consumes_actual_new))
  have offer : Bill (.run (.bind Source.yes (.call 1 0)) beforeOffer)
      (.leaf (.num 0)) 23 :=
    billBindLeaf (v:=offered) .lam
      (Bill.call (ρ:=extend offered beforeOffer) (i:=1) (j:=0) doMove)
  have main : Bill (.run body parent) (.leaf (.num 0)) 25 := by
    rw [exact_body]
    exact billBindLeaf (v:=receiver) .lam offer
  have setKeep : Bill (.run (.bind (.lam observerBody) body) (extend oldProof initial))
      (.leaf (.num 0)) 27 := billBindLeaf (v:=keep) .lam main
  exact billBindLeaf (v:=oldProof) (show Bill (.run Source.yes initial) (.leaf oldProof) 1 from .lam)
    setKeep

theorem adequate_handed_seed (g : Aperture.Descent.Stream) :
    Eval (.run program initial) (.leaf (.num 0)) ∧
    ∃ work, work ≤ 29 ∧ Steps g work [certified actual_total_cost] [] := by
  obtain ⟨w,quote,visits⟩ := clears_within_budget g [certified actual_total_cost]
  exact ⟨actual_total_cost.readback,w,by simpa [weight,certified] using quote,visits⟩

#print axioms exact_stock
#print axioms exact_body
#print axioms not_in_old_capture
#print axioms adequate_handed_seed

end Aperture.Tier.GentzenTypedECompositional.StockHanded
