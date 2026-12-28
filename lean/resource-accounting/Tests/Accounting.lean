import ResourceAccounting
set_option autoImplicit false
namespace ResourceAccounting.Tests
open StockSponsor
open StockSponsor.Live
open StockSponsor.Live.Gentzen (Wallet)

/-- A real higher-order bill: application unfolds a captured plan, not
a preassigned or externally supplied numerical weight. -/
def application : Bill := .apply (.fn (.reserve .stop) []) .unit
def bill : Bill := .both false (.cap .zero) application

theorem applicationFunded : Funded application :=
  Funded.fn (show Funded (.cap .zero) from Funded.cap Funded.zero)

theorem billFunded : Funded bill :=
  Funded.both false (Funded.cap Funded.zero) applicationFunded

theorem backed : Backed [bill] := by
  intro b h
  simp only [List.mem_singleton] at h
  subst b
  exact billFunded

def initial : Wallet := ⟨[bill],backed⟩

/-- The selector's single Bill.next? may choose one arm; the actual
agenda pop, in contrast, exposes both and must pay for both. -/
theorem chosenArm : bill.next? = some (.cap .zero) := rfl
theorem bothIssued : pop [bill] = some [.cap .zero,application] := rfl

theorem firstHalf : Moves 3 [bill] [application] :=
  .step rfl (.step rfl (.step rfl (.nil _)))

theorem lastHalf : Moves 3 [application] [] :=
  .step rfl (.step rfl (.step rfl (.nil _)))

theorem spent : Moves 6 [bill] [] := firstHalf.trans lastHalf

/-- Balance comes from the hereditary backed-queue recursion. -/
theorem exactBalance : initial.balance = 6 :=
  Wallet.exact_spend backed spent

theorem exactResidual : (Wallet.mk [application] (backed.moves firstHalf)).balance = 3 :=
  Wallet.exact_spend (backed.moves firstHalf) lastHalf

theorem exactPaid :
    initial.balance = (Wallet.mk [application] (backed.moves firstHalf)).balance + 3 :=
  Wallet.paid backed firstHalf

theorem accessible : Acc Falls ⟨[bill],0⟩ :=
  funded_wf _ backed

theorem noSecondPermission (n : Nat) :
    ¬ Moves (n+1) [bill] [bill,bill] :=
  no_copy bill [] backed n

theorem silentDebt : Falls ⟨[bill],0⟩ ⟨[bill],1⟩ :=
  ⟨0,.nil _,by decide⟩

#print axioms exactBalance
#print axioms exactResidual
#print axioms exactPaid
#print axioms accessible
#print axioms noSecondPermission
#print axioms silentDebt
end ResourceAccounting.Tests
