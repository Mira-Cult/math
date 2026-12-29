import SourceProofTransport.Sponsor.StockSponsorDescent
import ArithmeticCalculus.Support

/-!
**Search terms** · finite orders | Stock through Zω | exact original proof |
uniform total sequence | consistency from source-issued credit |
hypothetical contradiction | finite support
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
open Z3Source
open StockLazyShellLocal (rootHandle canonicalRoot)
open StockIndexedUnifiedBadTotal (contradiction root01 source01)
open StockIndexedUnifiedDeterministic (contradiction01)

theorem roof_eq (R : Root) (q : Seq) : bracket (canonicalRoot R q) = translate R.context q := by
  simp only [canonicalRoot,StockLazyShellLocal.bracketApp,StockLazyShellLocal.bracket_stamp,translate]

def original (R : Root) (q : Seq) (checked : infer R.context R.original = some q)
    (hk : 1 < R.context.length) (h : badRoof (translate R.context q) = true) :
    Nat → Certified :=
  descent hk (rootHandle R q checked hk) ((roof_eq R q).symm ▸ h)

theorem original_strict (R : Root) (q : Seq) (checked : infer R.context R.original = some q)
    (hk : 1 < R.context.length) (h : badRoof (translate R.context q) = true) (n : Nat) :
    Before (original R q checked hk h (n+1)) (original R q checked hk h n) :=
  strict_step hk (start (rootHandle R q checked hk) ((roof_eq R q).symm ▸ h)) n

theorem no_bad_original (R : Root) (q : Seq) (checked : infer R.context R.original = some q)
    (hk : 1 < R.context.length) : badRoof (translate R.context q) ≠ true :=
  fun h => no_chain (original R q checked hk h) (original_strict R q checked hk h)

def initial01 (hk : 1 < k) (p : Pf) (checked : infer (Ctx.empty k) p = some contradiction) :
    Note (wallet hk (root01 hk p checked)) := by
  unfold root01
  exact startingNote hk _ _

def marks01 (hk : 1 < k) (p : Pf) (checked : infer (Ctx.empty k) p = some contradiction)
    (n : Nat) : Certified :=
  ⟨sequence hk (root01 hk p checked) n,
    sequence_certificate hk _ ⟨initial01 hk p checked⟩ n⟩

theorem step01 (hk : 1 < k) (p : Pf) (checked : infer (Ctx.empty k) p = some contradiction)
    (n : Nat) :
    let s := contradiction01 hk p checked n
    let t := contradiction01 hk p checked (n+1)
    ClosedBadStep hk s.cmd s.badHere t.cmd t.badHere ∧
    (marks01 hk p checked n).val.bill = price hk s.cmd ∧
    Before (marks01 hk p checked (n+1)) (marks01 hk p checked n) :=
  ⟨(StockIndexedUnifiedDeterministic.exactContradiction01 hk p checked n).2.2,rfl,
    strict_step hk _ n⟩

theorem many_sorts (p : Pf) : 1 < Support.level p :=
  Nat.lt_of_lt_of_le (by decide : 1 < 3) (Nat.le_max_left _ _)

def uniformCheck (p : Pf) := Support.inferOmega p

/-- A total function of the two finite inputs, with a default on every
non-contradiction. The elaborated dependent branch uses the verified
deterministic cursor and its own guard and material implementations. -/
def Fomega (p : Pf) (n : Nat) : Mark :=
  if checked : uniformCheck p = some contradiction then
    (marks01 (many_sorts p) p checked n).val
  else ⟨.zero,0,0⟩

theorem Fomega_exact (p : Pf) (accepted : ∃ k, infer (Ctx.empty k) p = some contradiction)
    (n : Nat) :
    let checked := (Support.finiteSupport p contradiction).mpr accepted
    let s := contradiction01 (many_sorts p) p checked n
    let t := contradiction01 (many_sorts p) p checked (n+1)
    ClosedBadStep (many_sorts p) s.cmd s.badHere t.cmd t.badHere ∧
    (Fomega p n).bill = price (many_sorts p) s.cmd ∧
    Nonempty (Note (Fomega p n).bill) ∧
    compareMarks (Fomega p (n+1)) (Fomega p n) = true := by
  intro checked s t
  have valid : uniformCheck p = some contradiction := checked
  simp only [Fomega,dite_eq_left valid]
  obtain ⟨act,eq,less⟩ := step01 (many_sorts p) p checked n
  exact ⟨act,eq,(marks01 (many_sorts p) p checked n).property,compare_iff.mpr less⟩

theorem no_contradiction_omega (p : Pf) :
    ¬ ∃ k, infer (Ctx.empty k) p = some contradiction := by
  intro accepted
  let f (n : Nat) : Certified := ⟨Fomega p n,(Fomega_exact p accepted n).2.2.1⟩
  exact no_chain f (fun n => compare_iff.mp (Fomega_exact p accepted n).2.2.2)

#print axioms original_strict
#print axioms no_bad_original
#print axioms initial01
#print axioms Fomega
#print axioms Fomega_exact
#print axioms no_contradiction_omega

end StockSponsor
