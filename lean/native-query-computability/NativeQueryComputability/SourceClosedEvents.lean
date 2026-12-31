import NativeQueryComputability.SourceWalkExact
import NativeQueryComputability.SourceComprehensionMachine
import GradedClocks.Internal.ApertureTierProofOracle
/-! The actual source closed event producer. The original proof rule
compiler is implemented as a finite numerical walk. -/
namespace NativeQuery.SourceWalkExact
open Z3Source Aperture.Tier.Source
open NativeQuery.SourceLogicalEvents NativeQuery.SourceWalkState
open NativeQuery.SourceWalkFinish NativeQuery.SourceWalkStack
open NativeQuery.SourceNumberEvents NativeQuery.SourceCheckEvents
open NativeQuery.SourceExchangePlanCode NativeQuery.SourceFormulaTypeComputable
open NativeQuery.SourceEventComputable NativeQuery.SourceStableMachine
open Aperture.ComputabilityBridge.CanonicalStockCoding
open scoped Aperture.ComputabilityBridge.CanonicalStockCoding
open scoped NativeQuery.AddressedTypeCoding NativeQuery.NativeSyntaxPrimcodable

def rawWalk (e : Env) (p : Nat) : Events := walk (kitW complexLeaf) e p
theorem rawWalkComputable : Computable₂ rawWalk := walkComputable _ (effective complexLeaf complexLeafComputable)

def closedEvents (n p a : Nat) : Events :=
  realizeE (typeFold a) (rawWalk (Ctx.empty n,[(0,0)],[],[0]) p) (stableCode [(0,0)] a)

theorem emptyCtxPrim : Primrec Ctx.empty := by
  have h : Primrec (fun n : Nat=>Nat.rec (motive:=fun _=>Ctx) [] (fun _ v=>0::v) n) :=
    Primrec.nat_rec' Primrec.id (Primrec.const []) ((Primrec.list_cons.comp (Primrec.const 0) (Primrec.snd.comp Primrec.snd)).to₂)
  refine h.of_eq ?_
  intro n
  induction n with
  | zero=>rfl
  | succ n ih=>simp [Ctx.empty,List.replicate_succ,ih]
theorem closedEventsComputable : Computable (fun p : Nat×Nat×Nat=>closedEvents p.1 p.2.1 p.2.2) := by
  let X:=Nat×Nat×Nat
  let n : Computable (fun p : X=>p.1) := Computable.fst
  let p : Computable (fun p : X=>p.2.1) := Computable.fst.comp Computable.snd
  let a : Computable (fun p : X=>p.2.2) := Computable.snd.comp Computable.snd
  exact realizeC (typeFoldPrim.to_comp.comp a)
    (rawWalkComputable.comp ((emptyCtxPrim.to_comp.comp n).pair (Computable.const ([(0,0)],[],[0]))) p)
    (stableC (Computable.const [(0,0)]) a)
#print axioms rawWalkComputable
#print axioms closedEventsComputable
end NativeQuery.SourceWalkExact
