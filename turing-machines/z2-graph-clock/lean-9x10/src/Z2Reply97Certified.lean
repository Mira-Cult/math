import Z2Reply97Final
import Z2Prelude94Final

namespace Z2Reply97Certified
open TMLib.Sparse TMLib.Stream Z2Reply97Local
open Z2Reply97Final

theorem exactConfiguration (n : Nat) :
    observation97.run n=ConfigImage (phaseOn94 n) (observation94.run n) :=
  (conditionalAlignment sourcePaid ownedOnBlank n).1

theorem exactPrefix93 (n : Nat) :
    observation97.emittedPrefix n=Z2Prelude94Transport.sys93.emittedPrefix n :=
  (exactPrefix n).trans (Z2Prelude94Final.exactPrefix n)

theorem recurrenceAndPaid :
    PRE0Recurs observation97 ∧ ∀ n, Paid raw97 (observation97.run n) := by
  refine ⟨?_,allPaid⟩
  have old : PRE0Recurs observation94 := Z2Prelude94Final.recurrenceAndPaid.1
  intro k
  obtain ⟨pre,h,t,tail,w⟩ := old k
  exact ⟨pre,h,t,tail,(exactPrefix t).trans w⟩

end Z2Reply97Certified
#print axioms Z2Reply97Certified.exactConfiguration
#print axioms Z2Reply97Certified.exactPrefix93
#print axioms Z2Reply97Certified.recurrenceAndPaid
