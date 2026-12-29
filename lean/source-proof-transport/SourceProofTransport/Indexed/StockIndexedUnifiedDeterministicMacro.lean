import SourceProofTransport.Indexed.StockIndexedUnifiedDeterministic
import SourceProofTransport.Lazy.StockLazyUnifiedBoundaryMacro

set_option warningAsError true

namespace StockIndexedUnifiedDeterministic
open RichGentzen StockIndexedCutTree StockLazyUnifiedCommand StockLazyUnifiedFront
open StockTheoryLeafEnvelope (Root)
open StockArithmeticTerminal (badRoof)
open StockIndexedUnifiedBadPrefix (Cursor)
open StockLazyUnifiedAdminDebt (enters command Block Boundary MacroEdge)

instance entryDecidable {R : Root} {k : Nat} (s : Cursor R k) :
    Decidable (enters s.cmd) := by
  cases s.cmd <;> unfold enters <;> infer_instance

theorem oneOfReport {R : Root} {k : Nat} (hk : 1 < k)
    (s : Cursor R k) {D : Frame} {x : Cmd (Code R k) k D}
    {live : badRoof (bracket D) = true}
    (h : nextBad hk s.cmd s.badHere = .step D x live) :
    (one hk s).val = ⟨D,x,live⟩ := by
  unfold nextBad at h
  split at h <;> try contradiction
  rename_i a act
  cases h
  let v : {t : Cursor R k // ClosedBadStep hk s.cmd s.badHere t.cmd t.badHere} :=
    ⟨⟨(a.badSuccessor s.badHere).1,(a.badSuccessor s.badHere).2.1,live⟩,.action a act⟩
  have eq : tryStep hk s = some v := by
    unfold tryStep
    split <;> rename_i hit <;> rw [act] at hit <;> try contradiction
    cases Result.act.inj hit
    rfl
  exact congrArg Subtype.val (Option.get_of_eq_some (tryStepTotal hk s) eq)

def seekExec {R : Root} {k : Nat} (hk : 1 < k) : Nat → Cursor R k → Option (Nat × Cursor R k)
  | 0,s => if enters s.cmd then some (0,s) else none
  | n+1,s =>
    if enters s.cmd then some (0,s)
    else (seekExec hk n (one hk s).val).map (fun (i,t) => (i+1,t))

theorem seekOnBlock {R : Root} {k : Nat} {hk : 1 < k}
    {C D : Frame} {x : Cmd (Code R k) k C} {y : Cmd (Code R k) k D}
    {old : badRoof (bracket C) = true} {new : badRoof (bracket D) = true}
    {n : Nat} (b : Block hk x old n y new) (fuel : Nat) (enough : n ≤ fuel) :
    seekExec hk fuel ⟨C,x,old⟩ = some (n,⟨D,y,new⟩) := by
  induction b generalizing fuel with
  | stop h =>
    cases fuel <;> simp only [seekExec,ite_eq_left h]
  | @step C D F x y z old new last n live actual tail ih =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      have next := oneOfReport hk (⟨C,x,old⟩ : Cursor R k) actual
      rw [seekExec,ite_eq_right live,next,ih fuel (Nat.le_of_succ_le_succ enough)]
      rfl

theorem seekBeforeBlock {R : Root} {k : Nat} {hk : 1 < k}
    {C D : Frame} {x : Cmd (Code R k) k C} {y : Cmd (Code R k) k D}
    {old : badRoof (bracket C) = true} {new : badRoof (bracket D) = true}
    {n : Nat} (b : Block hk x old n y new) (fuel : Nat) (short : fuel < n) :
    seekExec hk fuel ⟨C,x,old⟩ = none := by
  induction b generalizing fuel with
  | stop _ => omega
  | @step C D F x y z old new last n live actual tail ih =>
    cases fuel with
    | zero => simp only [seekExec,ite_eq_right live]
    | succ fuel =>
      have next := oneOfReport hk (⟨C,x,old⟩ : Cursor R k) actual
      rw [seekExec,ite_eq_right live,next,ih fuel (Nat.lt_of_succ_lt_succ short)]
      rfl

def oneMacro {R : Root} {k : Nat} (hk : 1 < k) (s : Cursor R k) :
    Option (Nat × Cursor R k) :=
  let y := (one hk s).val
  (seekExec hk (command y.cmd + 1) y).map (fun (n,z) => (n+1,z))

/-- Exactly one selected source edge, followed by the first non-Exec
admin episode. Proof count includes the initial selected edge. -/
theorem oneMacroExact {R : Root} {k : Nat} (hk : 1 < k)
    (s : Cursor R k) (isEntry : enters s.cmd)
    (rooted : SelectedReached hk s.cmd s.badHere) :
    ∃ (n : Nat) (z : Cursor R k) (q : SelectedReached hk z.cmd z.badHere) (e : enters z.cmd),
      oneMacro hk s = some (n+1,z) ∧
      n ≤ command (one hk s).val.cmd + 1 ∧
      Block hk (one hk s).val.cmd (one hk s).val.badHere n z.cmd z.badHere ∧
      MacroEdge (show Boundary R k hk from ⟨⟨⟨s.ambient,s.cmd,s.badHere⟩,rooted⟩,isEntry⟩)
        (show Boundary R k hk from ⟨⟨⟨z.ambient,z.cmd,z.badHere⟩,q⟩,e⟩) := by
  let y := (one hk s).val
  obtain ⟨D,w,wBad,n,bound,b⟩ := Block.existsFirst hk y.cmd y.badHere
  let z : Cursor R k := ⟨D,w,wBad⟩
  let live : SelectedReached hk y.cmd y.badHere := .step rooted (one hk s).property
  have hit := seekOnBlock b (command y.cmd+1) bound
  have alg : oneMacro hk s = some (n+1,z) := by
    change (seekExec hk (command y.cmd+1) ⟨y.ambient,y.cmd,y.badHere⟩).map
      (fun (n,z) => (n+1,z)) = some (n+1,z)
    rw [hit]
    rfl
  exact ⟨n,z,b.rootedAfter live,b.endsEntry,alg,bound,b,
    ⟨⟨⟨⟨y.ambient,y.cmd,y.badHere⟩,live⟩,n,(one hk s).property,b,bound⟩⟩⟩

#print axioms oneOfReport
#print axioms seekOnBlock
#print axioms seekBeforeBlock
#print axioms oneMacroExact
end StockIndexedUnifiedDeterministic
