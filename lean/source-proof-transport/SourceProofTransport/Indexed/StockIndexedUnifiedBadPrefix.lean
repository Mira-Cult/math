import SourceProofTransport.Indexed.StockIndexedUnifiedCausalSupport
import SourceProofTransport.Lazy.StockLazyUnifiedFrontBad

set_option warningAsError true
set_option autoImplicit false

namespace StockIndexedUnifiedBadPrefix
open Z3Source RichGentzen RichGentzen.Signed StockIndexedCutTree
open StockTheoryLeafEnvelope (Root)
open StockArithmeticTerminal (bad badRoof badPositive badNegative noTree)
open StockLazyUnifiedCommand (Cmd)
open StockLazyUnifiedPlay (Action)
open StockLazyUnifiedCell (Env)
open StockLazyUnifiedFront (Code Guard Mount Pending BadResult next nextBad)
open StockIndexedUnifiedBoundaries (MatKey MatReply guardKey)
open TypedPartialObservation

structure Cursor (R : Root) (k : Nat) where
  ambient : Frame
  cmd : Cmd (Code R k) k ambient
  badHere : badRoof (bracket ambient) = true

def Cursor.asState {R : Root} {k : Nat} (s : Cursor R k) (turns : List Bool) :
    StockIndexedUnifiedPrefix.State R k := ⟨s.ambient,s.cmd,turns⟩

def seed {R : Root} {k : Nat} {F : Frame} (h : StockLazyShellLocal.Handle R k F)
    (badAtRoot : badRoof (bracket F) = true) : Cursor R k :=
  ⟨F,StockLazyUnifiedFront.seed h,badAtRoot⟩

inductive Stop (R : Root) (k : Nat) where
  | cutoff : Cursor R k → Stop R k
  | unsupported (s : Cursor R k) {F D : Frame} :
      StockLazyShellLocal.Handle R k F → Mount k F D → Env (Code R k) k s.ambient D → Stop R k

abbrev leafKey {R : Root} {k : Nat} {C : Frame} (p : Pending R k C) : MatKey R k :=
  .leaf (StockIndexedUnifiedFrontend23.Pending.key p)

def resumeLeaf {R : Root} {k : Nat} (s : Cursor R k) (p : Pending R k s.ambient)
    (b : MatReply (leafKey p)) : Cursor R k :=
  ⟨s.ambient,StockIndexedUnifiedFrontend23.resume p b,s.badHere⟩

def resumeGuard {R : Root} {k : Nat} (s : Cursor R k) {F D : Frame}
    (g : Guard R k F) (m : Mount k F D) (e : Env (Code R k) k s.ambient D)
    (b : MatReply (guardKey g)) : Cursor R k :=
  ⟨s.ambient,.exec (m.install (.ready b)) e,s.badHere⟩

/-- The successor is decided by the actual bad selector, never by a
client turn list or by a retrospectively identified equal formula. -/
def driveBad {R : Root} {k : Nat} (hk : 1 < k) :
    Nat → Cursor R k → Script (MatReply (R:=R) (k:=k)) (Stop R k)
  | 0,s => .ret (.cutoff s)
  | n+1,s =>
    match nextBad hk s.cmd s.badHere with
    | .step D j badNext => driveBad hk n ⟨D,j,badNext⟩
    | .pending p => .ask (leafKey p) (fun b => driveBad hk n (resumeLeaf s p b))
    | .guard g m e => .ask (guardKey g) (fun b => driveBad hk n (resumeGuard s g m e b))
    | .planError h m e => .ret (.unsupported s h m e)

inductive Edge {R : Root} {k : Nat} (hk : 1 < k) (v : Valuation (MatReply (R:=R) (k:=k))) :
    Cursor R k → Cursor R k → Prop where
  | advance {s : Cursor R k} {D : Frame} {j : Cmd (Code R k) k D}
      {w : badRoof (bracket D) = true} :
      nextBad hk s.cmd s.badHere = .step D j w → Edge hk v s ⟨D,j,w⟩
  | leaf {s : Cursor R k} (p : Pending R k s.ambient) (b : MatReply (leafKey p)) :
      nextBad hk s.cmd s.badHere = .pending p → v (leafKey p) = some b → Edge hk v s (resumeLeaf s p b)
  | guard {s : Cursor R k} {F D : Frame} (g : Guard R k F) (m : Mount k F D)
      (e : Env (Code R k) k s.ambient D) (b : MatReply (guardKey g)) :
      nextBad hk s.cmd s.badHere = .guard g m e → v (guardKey g) = some b →
        Edge hk v s (resumeGuard s g m e b)

inductive Reached {R : Root} {k : Nat} (hk : 1 < k) (v : Valuation (MatReply (R:=R) (k:=k))) :
    Nat → Cursor R k → Cursor R k → Prop where
  | here (s : Cursor R k) : Reached hk v 0 s s
  | step {n : Nat} {s t u : Cursor R k} :
      Edge hk v s t → Reached hk v n t u → Reached hk v (n+1) s u

inductive Requested {R : Root} {k : Nat} (hk : 1 < k) (s : Cursor R k) : MatKey R k → Prop where
  | leaf (p : Pending R k s.ambient) : nextBad hk s.cmd s.badHere = .pending p → Requested hk s (leafKey p)
  | guard {F D : Frame} (g : Guard R k F) (m : Mount k F D) (e : Env (Code R k) k s.ambient D) :
      nextBad hk s.cmd s.badHere = .guard g m e → Requested hk s (guardKey g)

theorem selectedActual {R : Root} {k : Nat} (hk : 1 < k) (s : Cursor R k) {q : MatKey R k}
    (h : Requested hk s q) : StockIndexedUnifiedPrefix.Selected hk (s.asState []) q := by
  cases h with
  | leaf p got =>
    cases eq : next hk s.cmd <;> simp only [nextBad,eq] at got
    all_goals try contradiction
    cases got
    exact .leaf _ eq
  | guard g m e got =>
    cases eq : next hk s.cmd <;> simp only [nextBad,eq] at got
    all_goals try contradiction
    cases got
    exact .guard _ _ _ eq

open StockIndexedUnifiedPrefix (follow)

theorem actionFollowsBad {R : Root} {k : Nat} {C : Frame}
    (a : Action (Code R k) k C) (old : badRoof (bracket C) = true) (tail : List Bool) :
    let b := a.badSuccessor old
    ∃ path : List Bool, follow a (path++tail) = some ⟨b.1,b.2.1,tail⟩ := by
  dsimp only
  cases a with
  | go j => exact ⟨[],rfl⟩
  | andF a b l r h L K =>
    by_cases test : bad b = true
    · refine ⟨[true],?_⟩
      simp only [Action.badSuccessor]
      erw [dite_eq_left test] <;> rfl
    · refine ⟨[false],?_⟩
      simp only [Action.badSuccessor]
      erw [dite_eq_right test] <;> rfl
  | andT _ _ _ _ h _ => exact False.elim (badPositive old _ h.mem)
  | fresh s a _ _ h _ _ =>
    have impossible : bad (E.all s a) = true := badNegative old h.mem
    cases impossible
  | betaT _ _ _ _ h _ => exact False.elim (badPositive old _ h.mem)
  | betaF s a t _ h _ =>
    have impossible : bad (E.ap (E.abs s a) t) = true := badNegative old h.mem
    cases impossible
  | notT _ _ h _ => exact False.elim (badPositive old _ h.mem)
  | notF a _ h _ =>
    have impossible : bad (E.neg a) = true := badNegative old h.mem
    cases impossible
  | allT _ _ _ _ h _ _ => exact False.elim (badPositive old _ h.mem)
  | done t audit => exact False.elim (noTree t old audit)
  | identity h _ => exact False.elim (badPositive old _ h.mem)

theorem edgeToActual {R : Root} {k : Nat} (hk : 1 < k)
    (v : Valuation (MatReply (R:=R) (k:=k))) {s t : Cursor R k} (step : Edge hk v s t)
    (tail : List Bool) :
    ∃ path, StockIndexedUnifiedPrefix.Edge hk v (s.asState (path++tail)) (t.asState tail) := by
  cases step with
  | advance got =>
    cases eq : next hk s.cmd <;> simp only [nextBad,eq] at got
    all_goals try contradiction
    rename_i action
    cases answer : action.badSuccessor s.badHere with
    | mk D y =>
      rcases y with ⟨j,w⟩
      try simp only [answer] at got
      cases got
      obtain ⟨xs,pick⟩ := actionFollowsBad action s.badHere tail
      exact ⟨xs,.action action eq (by simpa only [answer,Cursor.asState] using pick)⟩
  | leaf p b got pick =>
    cases eq : next hk s.cmd <;> simp only [nextBad,eq] at got
    all_goals try contradiction
    cases got
    exact ⟨[],StockIndexedUnifiedPrefix.Edge.leaf (s:=s.asState tail) p b eq pick⟩
  | guard g m e b got pick =>
    cases eq : next hk s.cmd <;> simp only [nextBad,eq] at got
    all_goals try contradiction
    cases got
    exact ⟨[],StockIndexedUnifiedPrefix.Edge.guard (s:=s.asState tail) g m e b eq pick⟩

theorem reachedToActual {R : Root} {k : Nat} (hk : 1 < k)
    (v : Valuation (MatReply (R:=R) (k:=k))) {n : Nat} {s t : Cursor R k}
    (trace : Reached hk v n s t) (tail : List Bool) :
    ∃ path, StockIndexedUnifiedPrefix.Reached hk v n (s.asState (path++tail)) (t.asState tail) := by
  induction trace with
  | here s => exact ⟨[],.here _⟩
  | step e _ ih =>
    obtain ⟨suffix,leg⟩ := ih
    obtain ⟨one,h⟩ := edgeToActual hk v e (suffix++tail)
    exact ⟨one++suffix,by rw [List.append_assoc]; exact .step h leg⟩

#print axioms actionFollowsBad
#print axioms selectedActual
#print axioms reachedToActual
end StockIndexedUnifiedBadPrefix
