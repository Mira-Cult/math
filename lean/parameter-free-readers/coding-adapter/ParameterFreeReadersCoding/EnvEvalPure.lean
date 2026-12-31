import ParameterFreeReadersCoding.EnvEvalOracleEquivalence
import ParameterFreeReaders.BuchholzIDEmptyBankTransport
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.ND
open Aperture.Bridge
variable {B : Bank} {truth : Nat→List Nat→Bool}

namespace LookupEquiv
variable {xs : List Nat} {e : NTerm} {σ : Nat→NTerm} {P Q : Formula}

def allowed (h : LookupEquiv B truth xs e σ P Q) (allow : Nat→Bool) : Prop :=
  h.forward.leastAllowed allow=true ∧ h.backward.leastAllowed allow=true

def fromEmpty (h : LookupEquiv emptySourceBank truth xs e σ P Q) (B : Bank) : LookupEquiv B truth xs e σ P Q :=
  ⟨h.forward.fromEmpty B,h.backward.fromEmpty B⟩

theorem fromEmpty_allowed (h : LookupEquiv emptySourceBank truth xs e σ P Q) (B : Bank) (allow : Nat→Bool) :
    (h.fromEmpty B).allowed allow :=
  ⟨h.forward.fromEmpty_noLeast B allow,h.backward.fromEmpty_noLeast B allow⟩
end LookupEquiv

/-- Produce the same literal formula equivalence by compiling the
actual source proof in the empty ID operator bank, then embedding its
proof tree in B. The resulting source proof uses no leastness leaf. -/
noncomputable def envEvalPure (parity : PRSource.GraphParity truth) (eq : Nat)
    (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y) (F : Formula) (e : NTerm) (σ : Nat→NTerm) :
    LookupEquiv B truth F.free e σ (F.subst σ) (envEval F e) :=
  (envEvalEquiv (B:=emptySourceBank) parity eq hEq F e σ).fromEmpty B

theorem envEvalPure_allowed (parity : PRSource.GraphParity truth) (eq : Nat)
    (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y) (F : Formula) (e : NTerm) (σ : Nat→NTerm) (allow : Nat→Bool) :
    (envEvalPure (B:=B) parity eq hEq F e σ).allowed allow :=
  (envEvalEquiv (B:=emptySourceBank) parity eq hEq F e σ).fromEmpty_allowed B allow

/-- The external-oracle interpreter likewise produces actual source
derivations with no use of any row's leastness, for every arbitrary
external NNF oracle template (including ambient parameters). -/
noncomputable def envEvalOraclePure (parity : PRSource.GraphParity truth) (eq : Nat)
    (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y) (F : Formula) (j : Nat) (e : NTerm) (σ : Nat→NTerm) (W : Formula) :
    LookupEquiv B truth F.free e σ ((F.subst σ).replace j W) (envEvalOracle F j W e) :=
  (envEvalOracleEquiv (B:=emptySourceBank) parity eq hEq F j e σ W).fromEmpty B

theorem envEvalOraclePure_allowed (parity : PRSource.GraphParity truth) (eq : Nat)
    (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y) (F : Formula) (j : Nat) (e : NTerm) (σ : Nat→NTerm) (W : Formula) (allow : Nat→Bool) :
    (envEvalOraclePure (B:=B) parity eq hEq F j e σ W).allowed allow :=
  (envEvalOracleEquiv (B:=emptySourceBank) parity eq hEq F j e σ W).fromEmpty_allowed B allow

#print axioms envEvalPure_allowed
#print axioms envEvalOraclePure_allowed
end ParameterFreeReaders.Buchholz.ID.ND
