# Lean to Stock: verified PRA fallback

This optional backend reuses the checked artifacts of Lean-to-PRA and the
existing source calculi. It imports neither a new arithmetic theory nor an
additional soundness axiom.

```lean
import LeanToStock

theorem ordinary (x : Nat) : 0+x=x := by
  induction x with
  | zero => rfl
  | succ i ih => exact congrArg Nat.succ ih

pra_compile_nat_certificate ordinary
stock_from_pra ordinary
#check ordinary_stock.goal
#check ordinary_stock.proofExists
```

`stock_from_pra` reuses an already compiled PRA artifact, preferring an
actual constructive compact certificate if present. Otherwise it accepts a
checked Nat proof-inspection or arbitrary-model semantic frontend artifact.
If no PRA artifact is registered, it reports the missing source compilation.
The resulting Stock artifact is cached by the generic dependency engine.

The actual transport uses:
1. `L2Logic.ACA0.Context.praLiteralTheorem`, the existing structural
   translation of the original Object.PRA derivation into the named
   arithmetic graph formulas of the ACA0 Hilbert calculus.
2. `ArithmeticCalculusL2.Named.aca0`, the existing literal translation from
   that Hilbert calculus into `Typed` proof data for the original static-sort
   Stock source checker, with its arithmetic-comprehension gate.

The target is an open scoped Stock goal with the original number-variable
arity and one unused real parameter. `actualChecker` proves that there
exists a literal `Z3Source.Pf` accepted by `Z3Source.infer` at exactly that
raw sequent and satisfying the original ACA gate. This is *proof existence*.
The existing Hilbert-to-Stock proof transporter returns `Nonempty Typed`.
This extension does not use a logical existence result to claim an
executable Stock proof printer. A compact executable PRA certificate is a
different artifact.

Both representation steps have separate exact standard semantic parity:
`translatedMeaning` follows the existing verified PR graph compiler;
`scopedNamedMeaning` interprets the actual scoped Stock constructors,
including the numeric/set binder environments, independently in the full
standard model. `praToStock` is a real instance of
`LeanToCalculus.ProofTransport` with literal derivability preservation and
standard meaning equivalence for every original quantifier-free PRA formula.
This uses neither an abstract strength comparison nor a semantic
completeness shortcut for the PRA-to-Stock transport.

## Acceptance tests

`LeanToStock.Tests` imports the actual compiled
`Aperture.Code.runPlus` theorem from the intrinsic ordinary-Nat regression,
transports its exact compact certificate, and states exact goal equality,
semantic readback and literal Stock checker admission. Both the ordinary Nat
and model-uniform semantic frontends are also tested as fallback sources.
Repeated commands verify cache reuse.

```sh
lake --wfail build LeanToStock +LeanToStock.Tests
```

Verified with Lean 4.36.0, strict source build 382 jobs; all printed proof
axioms are standard Lean axioms. The 11 locked dependency entries are sibling
source packages, without external network fetches.
