import OrdinalAnalysisAdaptersPAClockReflection436.PairedPrefixLocal
import OrdinalAnalysisAdaptersPAClockReflection436.PairedPrefixRank
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 9000000
namespace PALogic.Spec.PA.Signed.PairedPrefix
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed
open PALogic.Spec.PA.Signed.NormalizedIdentity (normalM viewM)
open PALogic.Spec.PA.Signed.Preproof
open Aperture.PRA.LiteralDiagonal.Model Aperture.PRA.LiteralDiagonal.StepDown
open Aperture.PRA.LiteralDiagonal.StepDown.SmallRank
open BeeperPA.Ordinal.Coding.Model OrdinalProperties.Goodstein.Model
open scoped Aperture.PRA.Packed
variable {M:Type}[Ops M][Model M]
attribute [local instance] Classical.propDecidable
private theorem ln (a b:Nat)(h:a≠b):(lit a:M)≠lit b:=fun e=>h (litInjective a b e)

def Live (s i:M):Prop:=F (ruleM s i)≠Z

theorem internalTail (s i:M)(n:Nat)(t:stage s=lit n)(nk:nextKind s i=Z):
    childTail s i=commonM (frame s)⊕ₚlit (4-(n+1)):=by
  rw [childTailExact,ite_eq_left nk,prefixPayload _ _ nk,tailExact,(mkFields _ _).1,(mkFields _ _).2,t]
  change commonM (frame s)⊕ₚ(lit 4⊖ₚlit (n+1))=_
  rw [MacroPrefix.litSub]

theorem phase0Room (s i:M)(t:stage s=Z):childTail s i=targetTail s i∧tail s=S (targetTail s i):=by
  have nk:nextKind s i=Z:=by rw [nextKindExact,kindAt,t,ite_eq_right (show (Z:M)≠lit 2 from ln 0 2 (by decide)),ite_eq_right (show (Z:M)≠lit 3 from ln 0 3 (by decide))]
  have r:F (ruleM s i)=lit 2:=by rw [ruleExact,ruleAt,t,ite_eq_left rfl,viewM,fstPair]
  rw [targetTailExact,r,ite_eq_right (ln 2 4 (by decide)),t,ite_eq_right (show (Z:M)≠lit 3 from ln 0 3 (by decide)),internalTail s i 0 t nk,tailAt s 0 t]
  exact ⟨rfl,addS _ _⟩

theorem phase1Room (s i:M)(t:stage s=O):childTail s i=targetTail s i∧tail s=S (targetTail s i):=by
  have nk:nextKind s i=Z:=by rw [nextKindExact,kindAt,t,ite_eq_right (show (O:M)≠lit 2 from ln 1 2 (by decide)),ite_eq_right (show (O:M)≠lit 3 from ln 1 3 (by decide))]
  have r:F (ruleM s i)=lit 2:=by rw [ruleExact,ruleAt,t,ite_eq_right (show (O:M)≠Z from ln 1 0 (by decide)),ite_eq_left rfl,viewM,fstPair]
  rw [targetTailExact,r,ite_eq_right (ln 2 4 (by decide)),t,ite_eq_right (show (O:M)≠lit 3 from ln 1 3 (by decide)),internalTail s i 1 t nk,tailAt s 1 t]
  exact ⟨rfl,addS _ _⟩

theorem phase2NineRoom (s i:M)(t:stage s=lit 2)(ht:tag (frame s)=lit 9):childTail s i=targetTail s i∧tail s=S (targetTail s i):=by
  have neq:tag (frame s)≠lit 7:=by rw [ht];exact ln 9 7 (by decide)
  have nk:nextKind s i=Z:=by rw [nextKindExact,kindAt,t,ite_eq_left rfl,ite_eq_right neq]
  have r:F (ruleM s i)=lit 2:=by rw [ruleExact,ruleAt,t,ite_eq_right (show (lit 2:M)≠Z from ln 2 0 (by decide)),ite_eq_right (show (lit 2:M)≠O from ln 2 1 (by decide)),ite_eq_left rfl,ite_eq_right neq,viewM,fstPair]
  rw [targetTailExact,r,ite_eq_right (ln 2 4 (by decide)),t,ite_eq_right (ln 2 3 (by decide)),internalTail s i 2 t nk,tailAt s 2 t]
  exact ⟨rfl,addS _ _⟩

theorem phase2SevenRoom (s i:M)(t:stage s=lit 2)(ht:tag (frame s)=lit 7):childTail s i≤ₚtargetTail s i∧tail s=S (S (targetTail s i)):=by
  have r:F (ruleM s i)=lit 4:=by rw [ruleExact,ruleAt,t,ite_eq_right (show (lit 2:M)≠Z from ln 2 0 (by decide)),ite_eq_right (show (lit 2:M)≠O from ln 2 1 (by decide)),ite_eq_left rfl,ite_eq_left ht,viewM,fstPair]
  rw [targetTailExact,r,ite_eq_left rfl,tailAt s 2 t]
  refine ⟨?_,by rw [show (lit (4-2):M)=S (S Z) from rfl,addS,addS,addZ]⟩
  rw [commonM,ite_eq_left ht,pairTailM,ite_eq_left ht]
  have bound:PairedProper.tail (normalM (pair7M (frame s)))≤ₚnormMax (PairedProper.tail (normalM (pair7M (frame s)))) (S (S (witness (frame s)))) ∧
    S (S (witness (frame s)))≤ₚnormMax (PairedProper.tail (normalM (pair7M (frame s)))) (S (S (witness (frame s)))) := (normMaxLe _ _ _).mp (leR _)
  by_cases z:i=Z
  · have nk:nextKind s i=lit 2:=by rw [nextKindExact,kindAt,t,ite_eq_left rfl,ite_eq_left ht,ite_eq_left z]
    rw [childTailExact,nk,ite_eq_right (show (lit 2:M)≠Z from ln 2 0 (by decide)),ite_eq_right (show (lit 2:M)≠O from ln 2 1 (by decide)),ite_eq_left rfl]
    exact bound.2
  · have nk:nextKind s i=O:=by rw [nextKindExact,kindAt,t,ite_eq_left rfl,ite_eq_left ht,ite_eq_right z]
    rw [childTailExact,nk,ite_eq_right (show (O:M)≠Z from ln 1 0 (by decide)),ite_eq_left rfl,pairedPayload _ _ nk,ite_eq_left ht]
    exact bound.1

theorem phase3Room (s i:M)(t:stage s=lit 3)(ht:tag (frame s)=lit 9):childTail s i=targetTail s i∧tail s=S (targetTail s i):=by
  have r:F (ruleM s i)=lit 2:=by rw [ruleExact,ruleAt,t,ite_eq_right (show (lit 3:M)≠Z from ln 3 0 (by decide)),ite_eq_right (show (lit 3:M)≠O from ln 3 1 (by decide)),ite_eq_right (ln 3 2 (by decide)),ite_eq_left rfl,viewM,fstPair]
  rw [targetTailExact,r,ite_eq_right (ln 2 4 (by decide)),t,ite_eq_left rfl,tailAt s 3 t]
  refine ⟨?_,by rw [show (lit (4-3):M)=S Z from rfl,addS,addZ]⟩
  by_cases z:F (eq9M (frame s))=Z
  · have nk:nextKind s i=Z:=by rw [nextKindExact,kindAt,t,ite_eq_right (ln 3 2 (by decide)),ite_eq_left rfl,ite_eq_left z]
    rw [internalTail s i 3 t nk];exact addZ _
  · have neq:tag (frame s)≠lit 7:=by rw [ht];exact ln 9 7 (by decide)
    have nk:nextKind s i=O:=by rw [nextKindExact,kindAt,t,ite_eq_right (ln 3 2 (by decide)),ite_eq_left rfl,ite_eq_right z]
    rw [childTailExact,nk,ite_eq_right (show (O:M)≠Z from ln 1 0 (by decide)),ite_eq_left rfl,pairedPayload _ _ nk,ite_eq_right neq,commonM,ite_eq_right neq,pairTailM,ite_eq_right neq,ite_eq_right z]

#print axioms phase2SevenRoom
#print axioms phase3Room
end PALogic.Spec.PA.Signed.PairedPrefix
