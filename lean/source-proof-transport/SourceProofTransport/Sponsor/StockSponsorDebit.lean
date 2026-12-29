import SourceProofTransport.Sponsor.StockSponsorPlay

/-!
**Search terms** · exact debit | all source rules | retained material |
deterministic guard | arithmetic zipper | priced administrative move
-/

set_option autoImplicit false
set_option warningAsError true

namespace StockSponsor
open RichGentzen RichGentzen.Signed StockIndexedCutTree
open StockTheoryLeafEnvelope (Root)
open StockLazyShellLocal (Handle Leaf)
open StockLazyUnifiedFront
open StockLazyUnifiedCommand (Instr Cmd readyHead codeTransport)
open StockLazyUnifiedCell (Cell Env Kont)
open StockLazyLogicalPlan (routeIndices)
open StockIndexedCutTree.Full (ILine)

variable {R : Root} {k : Nat} {C F D : Frame}

open StockArithmeticTerminal (bad badRoof badPositive badNegative)
open StockLazyUnifiedPlay
open StockReadyMath (Zig rootBeta)
open StockReadyAll (appendZig reverseZig pathZig rigidEq)
open StockIndexedUnifiedDeterministic (one tryStep iterate oneMacro)
open StockIndexedUnifiedBadPrefix (Cursor)
open StockLazyUnifiedAdminDebt (enters command Block)

/-- Computed from the current state. Arithmetic traversal stutters
except at the actual calls to a hypothesis or a final continuation. -/
def charge : Cmd (Code R k) k C → Nat
  | .exec .. => 1
  | .play p q _ => headCount (signedView p).head (signedView q).head
  | .arith (.hyp ..) _ _ | .retLine _ (.use _) => 1
  | _ => 0

theorem charge_bound (x : Cmd (Code R k) k C) : charge x ≤ 3 := by
  cases x with
  | exec => exact Nat.le_succ_of_le (Nat.le_succ _)
  | play p q _ => exact (headCount_range (signedView p).head (signedView q).head).2
  | arith d _ _ => cases d <;> simp [charge]
  | retLine _ j => cases j <;> simp [charge]

theorem charge_entry {x : Cmd (Code R k) k C} (e : enters x) : charge x = 1 := by
  cases x <;> first | rfl | contradiction

theorem arithmetic (hk : 1 < k) {x y : E} (d : ILine k F x y)
    (g : Env (Code R k) k C F) (j : Kont (Code R k) k C x y)
    (h : badRoof (bracket C) = true) :
    Spends (charge (.arith d g j)) (price hk (.arith d g j)) (after hk h (arithStep d g j)) := by
  cases d with
  | hyp x y read =>
    change Spends 1 (.apply (pass (get (env hk g) read.slot) (kont hk j)) .unit) _
    rw [read_cell]
    exact .one rfl
  | trans | add | mul =>
    rw [price,ILine.hypotheses,pending_append]
    exact .nil _
  | _ => exact .nil _

theorem returnLine (hk : 1 < k) {x y : E} (d : ILine k C x y)
    (j : Kont (Code R k) k C x y) (h : badRoof (bracket C) = true) :
    Spends (charge (.retLine d j)) (price hk (.retLine d j)) (after hk h (retLineStep d j)) := by
  cases j with
  | use => exact .one rfl
  | refute t =>
    exact False.elim (StockArithmeticTerminal.noTree (k:=k) (.impossible t d.erase) h
      (by simp [Tree.check,d.erase_check]))
  | _ => exact .nil _

theorem instruction_exact (hk : 1 < k) (i : Instr (Code R k) k F)
    (g : Env (Code R k) k C F) :
    (instruction (write hk) i).fill (env hk g) =
      .cap (price hk (StockLazyUnifiedCommand.exec i g)) := by
  cases i <;> simp only [instruction,thin,cut,splitAt,offer,family,extend,aliasAt,haltAt,
    link,chargeLine,Plan.fill,Arg.fill,pending_fill,read_cell,pull_env,
    StockLazyUnifiedCommand.exec,price,env,cell,kont] <;> rfl

/-- Specify a result's price by the actual deterministic publication.
No choice of an arbitrary body for a guard is allowed here. -/
def receipt (hk : 1 < k) (old : badRoof (bracket C) = true) : Result R k C → Bill
  | .act a => after hk old a
  | .pending p => price hk (.exec (p.mount.install (.ready (material hk p.leaf))) p.env)
  | .guard g m e => price hk ((guardBody hk g).resume m e)
  | .uncompiled .. => .zero

theorem enter_exact (hk : 1 < k) (c : Code R k F) (g : Env (Code R k) k C F)
    (old : badRoof (bracket C) = true) :
    price hk (.exec c g) = .cap (receipt hk old (next hk (.exec c g))) := by
  rw [price,write_eq,next]
  have comp := selectedCompiled hk c
  cases e : revealHead hk c with
  | rule i => exact instruction_exact hk i g
  | ident l r =>
    change Bill.cap (.apply (get (env hk g) l.slot) (get (env hk g) r.slot)) = _
    rw [read_cell,read_cell]
    rfl
  | demand l m =>
    change _ = Bill.cap ((write hk (m.install (.ready (material hk l)))).fill (env hk g))
    rw [write_mount]
    rfl
  | guard q m =>
    change _ = Bill.cap ((write hk (m.install (.ready (guardBody hk q).body))).fill (env hk g))
    rw [write_mount]
    rfl
  | uncompiled => rw [e] at comp; exact False.elim comp

theorem exact_debit (hk : 1 < k) (x : Cmd (Code R k) k C) (old : badRoof (bracket C) = true) :
    Spends (charge x) (price hk x) (receipt hk old (next hk x)) := by
  cases x with
  | exec c g => rw [enter_exact hk c g old]; exact .one rfl
  | play p q z => exact play_spends hk p q z old
  | arith d g j => exact arithmetic hk d g j old
  | retLine d j => exact returnLine hk d j old

#print axioms instruction_exact
#print axioms enter_exact
#print axioms exact_debit

end StockSponsor
