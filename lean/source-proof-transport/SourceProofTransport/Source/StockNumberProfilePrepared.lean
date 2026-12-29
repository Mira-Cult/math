import SourceProofTransport.Source.StockNumberProfileAuthored

/-! Independent exact count of the actual published linked Number proof.
The quote is only the original term, source layout, and four scalar
counters. Old guarded admission and Tree.audit remain separate gates. -/
namespace StockNumberProfilePrepared
open Z3Source RichGentzen RichGentzen.Signed
open StockPALeavesSymbolicSix
open StockPALeavesSymbolicThree (impF rightF testBody stepBody)
open StockNumberProfileCore StockNumberProfileAuthored
open StockScopedLinkedNumber

def quote (ν : Names) (L : Layout) (t : NumTm) : Nat :=
  7+authored ν L t ⟨false,0,5,11⟩

theorem readyOfGuarded {k ν L C t} (gate : guarded k ν L C t = true) :
    ready L t := by
  intro i hi
  have u : usable k ν L C i = true := List.all_eq_true.mp gate i hi
  cases e : L[i]? with
  | none => simp [usable,e] at u
  | some b => rfl

theorem exactCost {k ν L C t p} (selected : prepareNumber k ν L t C = some p) :
    cost p = quote ν L t := by
  cases admissible : guarded k ν L C t with
  | false => simp [prepareNumber,admissible] at selected
  | true =>
    let v := num ν t
    let n := bound C
    let w := E.p 1 n
    let i := E.invariant w
    let j := E.induct w
    let G := E.conj i j
    let z := E.ap w .zero
    let M := E.ap w v
    let F := [pos z,pos (stepBody w),pos i,pos j] ++ rightF G M (neg (E.arr G M) :: C)
    let q := base w
    let body := program ν L t q F (fun _ => close q v)
    let literal := Tree.fresh 1 (testBody v) n (impF G M (.andT i j (.andT z (stepBody w) body)))
    have equation : prepareNumber k ν L t C =
        (if literal.audit k C then some literal else none) := by
      unfold prepareNumber
      rw [admissible]
      rfl
    rw [equation] at selected
    split at selected
    · have same := Option.some.inj selected
      subst p
      have shape : cost body = authored ν L t ⟨false,0,5,11⟩+1 :=
        programCost ν L t (readyOfGuarded admissible) (checkBase w) F (fun _ => closed q v)
      simp only [literal,forallF,arrowF,conjT,shape,quote]
      omega
    · contradiction

namespace Smoke
open StockScopedLinkedNumber.Smoke (t ν L)
theorem scalar : quote ν L t = 236 := by decide
end Smoke
#print axioms exactCost

end StockNumberProfilePrepared
