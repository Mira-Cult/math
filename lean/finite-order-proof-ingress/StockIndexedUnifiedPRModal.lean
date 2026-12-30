import SourceProofTransport.Indexed.StockIndexedUnifiedPRArithmetic
import SourceProofTransport.Lazy.StockLazyUnifiedDebtBreakdown

set_option warningAsError true
set_option autoImplicit false

namespace StockIndexedUnifiedPRModal
open Aperture.Bridge Aperture.Code Aperture.Batch
open RichGentzen RichGentzen.Signed StockIndexedCutTree
open StockReadyAll (reverseZig appendZig)
open StockReadyMath (Zig rootBeta)
open StockTheoryLeafEnvelope (Root)
open StockLazyUnifiedCell (Cell Kont)
open StockLazyUnifiedCommand (Cmd)
open StockLazyUnifiedPlay
open StockLazyUnifiedFront (Code next)
open StockIndexedUnifiedBadPrefix (Cursor)
open StockIndexedUnifiedDeterministic (tryStep)
open StockArithmeticTerminal (badRoof badPositive badNegative noTree)
open StockIndexedCutTree.Full (ILine)
open StockLazyUnifiedAdminDebt (enters)
open StockReadyMath (Path)
open StockIndexedUnifiedPRPaint (termWord)
open StockIndexedUnifiedPRArithmetic
open StockIndexedUnifiedPRScaffold (nodeCode)
open StockIndexedUnifiedPRPaintThin (node2 node2Exact node3 node3Exact)
open StockIndexedUnifiedFiniteWords
  (ArenaWords commandWord frameWord cellWord zigWord lineWord kontWord)

def modalPR : PR 2 :=
  let C := PR.proj 0
  let p := PR.proj 1
  let f := field p
  let play := quad 86 C
  let nilPath := unary 54
  matchTag p 111
    (play (unary 63 (node2 73 (f 4) (f 2))) (f 3) (nilPath (unary 10 (f 1))))
    (matchTag p 112
      (play (f 4) (quad 68 (f 1) (f 2) (f 3) (node2 73 (f 6) (f 5)))
        (nilPath (node2 12 (f 1) (f 2))))
    (matchTag p 113
      (play (f 3) (unary 64 (node2 72 (f 4) (f 2))) (nilPath (unary 10 (f 1))))
    (matchTag p 114 (play (f 2) (f 3) (nilPath (f 1)))
    (matchTag p 115 (node3 88 C (f 1) (f 2)) .zero))))

def model (C p : Nat) : Nat :=
  let f := inspectWord p
  let play := fun a b z => nodeCode 86 [C,a,b,nodeCode 54 [z]]
  if f 0 = 111 then play (nodeCode 63 [nodeCode 73 [f 4,f 2]]) (f 3) (nodeCode 10 [f 1])
  else if f 0 = 112 then
    play (f 4) (nodeCode 68 [f 1,f 2,f 3,nodeCode 73 [f 6,f 5]]) (nodeCode 12 [f 1,f 2])
  else if f 0 = 113 then play (f 3) (nodeCode 64 [nodeCode 72 [f 4,f 2]]) (nodeCode 10 [f 1])
  else if f 0 = 114 then play (f 2) (f 3) (f 1)
  else if f 0 = 115 then nodeCode 88 [C,f 1,f 2] else 0

theorem modalEval (C p : Nat) : test modalPR C p = model C p := by
  unfold test modalPR model
  simp only [matchTagRun,quadExact,node3Exact,node2Exact,unaryExact,fieldRun,PR.eval]
  rfl

theorem posOutOpcode {R : Root} {k : Nat} {C : Frame} {a b : E} {n : Nat}
    (W : ArenaWords R k) (ops : ScopeOps (Code R k) k)
    (w : Cell (Code R k) k C (neg (.neg a))) (q : NHead (Code R k) k C b)
    (z : Zig rootBeta a b n) :
    test modalPR (frameWord C) (nodeCode 111
      [termWord a,cellWord W q.value,cellWord W w,zigWord (reverseZig z)]) =
    goWord W (heads ops (.posOut w) q z) := by
  simp [modalEval,model,inspectNode,heads,goWord,commandWord,cellWord,zigWord,termWord]

theorem specOutOpcode {R : Root} {k : Nat} {C : Frame} {s : Nat} {a b t : E} {n : Nat}
    (W : ArenaWords R k) (ops : ScopeOps (Code R k) k)
    (typed : t.kind k [] = some (.obj s)) (w : Cell (Code R k) k C (pos (.all s a)))
    (q : NHead (Code R k) k C b) (z : Zig rootBeta (t.plug 0 a) b n) :
    test modalPR (frameWord C) (nodeCode 112
      [s,termWord a,termWord t,cellWord W w,cellWord W q.value,zigWord (reverseZig z)]) =
    goWord W (heads ops (.specOut t typed w) q z) := by
  simp [modalEval,model,inspectNode,heads,goWord,commandWord,cellWord,zigWord,termWord]

theorem negOutOpcode {R : Root} {k : Nat} {C : Frame} {a b : E} {n : Nat}
    (W : ArenaWords R k) (ops : ScopeOps (Code R k) k)
    (p : PCore (Code R k) k C a) (w : Cell (Code R k) k C (pos (.neg b)))
    (z : Zig rootBeta a b n) :
    test modalPR (frameWord C) (nodeCode 113
      [termWord b,cellWord W p.value,cellWord W w,zigWord z]) =
    goWord W (heads ops (.core p) (.negOut w) z) := by
  simp [modalEval,model,inspectNode,heads,runNegativeOut,goWord,commandWord,cellWord,zigWord,termWord]

theorem polarityOpcode {R : Root} {k : Nat} {C : Frame} {a : E}
    (W : ArenaWords R k) (ops : ScopeOps (Code R k) k)
    (p : Cell (Code R k) k C (pos a)) (q : Cell (Code R k) k C (neg a)) :
    test modalPR (frameWord C) (nodeCode 114 [termWord a,cellWord W p,cellWord W q]) =
    goWord W (coreToCore ops (.deny q) (.affirm p)) := by
  rw [show coreToCore ops (.deny q) (.affirm p) = .go (.play p q (.nil a)) from rfl]
  simp [modalEval,model,inspectNode,goWord,commandWord,zigWord]

theorem lineOpcode {R : Root} {k : Nat} {C : Frame} {x y : E}
    (W : ArenaWords R k) (ops : ScopeOps (Code R k) k)
    (p : Full.ILine k C x y) (q : Kont (Code R k) k C x y) :
    test modalPR (frameWord C) (nodeCode 115 [lineWord p,kontWord W q]) =
    goWord W (coreToCore ops (.line p) (.takeLine q)) := by
  simp [modalEval,model,inspectNode,goWord,commandWord,coreToCore,
    E.eq.noConfusion,E.noConfusion]

theorem actualGo {R : Root} {k : Nat} (hk : 1 < k) {C : Frame}
    (W : ArenaWords R k) (x y : Cmd (Code R k) k C)
    (bad : badRoof (bracket C) = true) (head : next hk x = .act (.go y)) :
    (tryStep hk (⟨C,x,bad⟩ : Cursor R k)).map (fun t => commandWord W t.val.cmd) = some (commandWord W y) := by
  unfold tryStep
  split
  · rename_i a observed
    have same := StockLazyUnifiedFront.Result.act.inj (observed.symm.trans head)
    cases same
    rfl
  all_goals
    rename_i observed
    rw [head] at observed
    contradiction

theorem coreNeutralNotGo {R : Root} {k : Nat} {C : Frame} {a b : E} {n : Nat} {r : Role}
    (ops : ScopeOps (Code R k) k) (p : PCore (Code R k) k C a)
    (q : Read C r (neg b)) (z : Zig rootBeta a b n)
    (bad : badRoof (bracket C) = true) (y : Cmd (Code R k) k C) :
    coreToNeutral ops p q z ≠ .go y := by
  unfold coreToNeutral
  obtain ⟨⟨_,walk⟩,_⟩ := (reverseZig z).toRigid p.rigid
  cases walk with
  | nil =>
    change emitPosCore ops p q ≠ .go y
    cases p <;> intro h <;> cases h
  | cons edge _ =>
    obtain ⟨s,body,term,h0,_⟩ := StockReadyAll.betaHead edge
    cases h0
    have impossible := badNegative bad q.mem
    cases impossible

/-- Typed menu of the same-ambient non-Exec modal transitions. A
constructor speaks about the actual exposed heads, never an equal
payload on some other route. -/
theorem quietGoPacket {R : Root} {k : Nat} {C : Frame} {a b : E} {n : Nat}
    (W : ArenaWords R k) (ops : ScopeOps (Code R k) k)
    (p : PHead (Code R k) k C a) (q : NHead (Code R k) k C b)
    (z : Zig rootBeta a b n) (bad : badRoof (bracket C) = true)
    (y : Cmd (Code R k) k C) (actual : heads ops p q z = .go y) (quiet : ¬ enters y) :
    ∃ packet, test modalPR (frameWord C) packet = commandWord W y := by
  cases p with
  | neutral v => exact False.elim (badPositive bad _ v.mem)
  | clos T g =>
    have sel := Action.go.inj actual
    cases sel
    exact False.elim (quiet trivial)
  | posOut w =>
    refine ⟨nodeCode 111 [termWord a,cellWord W q.value,cellWord W w,zigWord (reverseZig z)],?_⟩
    rw [posOutOpcode W ops w q z,actual]
    rfl
  | specOut t typed w =>
    rename_i s body
    refine ⟨nodeCode 112 [s,termWord body,termWord t,cellWord W w,cellWord W q.value,zigWord (reverseZig z)],?_⟩
    rw [specOutOpcode W ops typed w q z,actual]
    rfl
  | core v =>
    cases q with
    | neutral r => exact False.elim (coreNeutralNotGo ops v r z bad y actual)
    | negOut w =>
      refine ⟨nodeCode 113 [termWord b,cellWord W v.value,cellWord W w,zigWord z],?_⟩
      rw [negOutOpcode W ops v w z,actual]
      rfl
    | core w =>
      have same := StockReadyAll.rigidEq z v.rigid w.rigid
      cases same
      change coreToCore ops v w = .go y at actual
      cases v <;> cases w
      case pair.split _ _ T g =>
        have sel := Action.go.inj actual
        cases sel
        exact False.elim (quiet trivial)
      case family.request _ _ _ _ t ht f =>
        have sel := Action.go.inj actual
        cases sel
        exact False.elim (quiet trivial)
      case deny.affirm q p =>
        rename_i operand
        refine ⟨nodeCode 114 [termWord operand,cellWord W p,cellWord W q],?_⟩
        rw [polarityOpcode W ops p q,actual]
        rfl
      case line.takeLine p q =>
        refine ⟨nodeCode 115 [lineWord p,kontWord W q],?_⟩
        rw [lineOpcode W ops p q,actual]
        rfl

#print axioms quietGoPacket
#print axioms posOutOpcode
#print axioms specOutOpcode
#print axioms negOutOpcode
#print axioms polarityOpcode
#print axioms lineOpcode
#print axioms actualGo
end StockIndexedUnifiedPRModal
