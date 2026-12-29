import SourceProofTransport.Source.StockReadyAll
import SourceProofTransport.Source.StockKnownNatReflTotal
import SourceProofTransport.Indexed.StockIndexedCutTreeLift

namespace StockDeferredReadyAll
open Z3Source RichGentzen RichGentzen.Signed RichGentzen.Internal
open StockTheoryLeafEnvelope
open StockIndexedCutTree (Frame bracket)
open StockIndexedCutTree.Full (ITree)
open StockArithmeticTerminal (badRoof)
open StockReadyAll (Cmd BadState kickoff nextBadState iterateBad)

-- A first-order source request. The selected policy is part of this fixed dispatcher.
-- In particular this record contains no literal, typed input tree, success equation, or Kit callback.
structure PendingNat {R : Root} {path : Site} (s : Sealed R path) (F : Frame) where
  roof : bracket F = s.request.target
  term : NumTm
  rule : s.request.rule = .eqRefl .nat (.num term)
  height : 1 < s.request.context.length
  syntaxOK : term.wf s.request.context = true
  sorted : well s.request.context.length s.request.target = true
  guards : ∀ i ∈ StockScopedNumber.uses term,
    s.request.target[i]? = some (pos (.number (nominal s.request.scope .nat i)))
  destination : ∃ ix, StockTheoryRelationAdapters.physical s.request (.right 0)
    (neg (.equality .nat (RichGentzen.num (nominal s.request.scope) term)
      (RichGentzen.num (nominal s.request.scope) term))) = some ix

structure Installed {R : Root} {path : Site} (s : Sealed R path) (F : Frame) where
  roof : bracket F = s.request.target
  reply : Reply
  selected : construct s StockAllTheoryDirect.knownTheory = some reply
  checked : reply.proof.audit s.request.context.length s.request.target = true
  code : ITree s.request.context.length F
  exactLiteral : code.erase = reply.proof

theorem selected_audit {R : Root} {path : Site} {s : Sealed R path} {K : Kit}
    {a : Reply} (h : construct s K = some a) :
    a.proof.audit s.request.context.length s.request.target = true := by
  unfold construct at h
  cases eq : K s.request with
  | none => simp [eq] at h
  | some b =>
    by_cases hb : accept s b = true
    · have aEq : b = a := by simpa [eq,hb] using h
      subst a
      exact (Bool.and_eq_true_iff.mp hb).2
    · simp [eq,hb] at h

theorem PendingNat.produces {R : Root} {path : Site} {s : Sealed R path} {F : Frame}
    (d : PendingNat s F) : (construct s StockAllTheoryDirect.knownTheory).isSome = true := by
  obtain ⟨p,audit,call⟩ := StockKnownNatReflTotal.knownSome s d.term d.rule
    d.height d.syntaxOK d.sorted d.guards d.destination
  have exact : (StockLogicalBase.embed p).audit s.request.context.length s.request.target = true := by
    change (well s.request.context.length s.request.target &&
      (StockLogicalBase.embed p).check s.request.context.length s.request.target) = true
    rw [StockLogicalBase.embed_check]
    exact audit
  simp [construct,call,accept,exact]

/-- The only evaluator call is on demand. The check that removes the none branch
is independent source totality at this strict prepared Nat head. -/
def serveNat {R : Root} {path : Site} {s : Sealed R path} {F : Frame}
    (d : PendingNat s F) : Installed s F :=
  match e : construct s StockAllTheoryDirect.knownTheory with
  | none => False.elim (by simpa [e] using d.produces)
  | some reply =>
      have checked := selected_audit e
      let p := StockIndexedCutTree.Full.Lift.annotateTree s.request.context.length F [] reply.proof
        (by rw [d.roof]; exact (Bool.and_eq_true_iff.mp checked).2)
      ⟨d.roof,reply,e,checked,p.val,p.property⟩

def startSelectedBad {R : Root} {path : Site} {s : Sealed R path} {F : Frame}
    (boot : Installed s F) (h : badRoof (bracket F) = true) :
    BadState s.request.context.length := ⟨F,⟨kickoff boot.code,h⟩⟩

structure Frontier {R : Root} {path : Site} (s : Sealed R path) (F : Frame)
    (h : badRoof (bracket F) = true) where
  original : Installed s F
  tick : Nat
  current : BadState s.request.context.length
  lineage : current = iterateBad (startSelectedBad original h) tick

def Frontier.boot {R : Root} {path : Site} {s : Sealed R path} {F : Frame}
    {h : badRoof (bracket F) = true} (boot : Installed s F) : Frontier s F h :=
  ⟨boot,0,startSelectedBad boot h,rfl⟩

def Frontier.next {R : Root} {path : Site} {s : Sealed R path} {F : Frame}
    {h : badRoof (bracket F) = true} (f : Frontier s F h) : Frontier s F h :=
  ⟨f.original,f.tick+1,nextBadState f.current,congrArg nextBadState f.lineage⟩

-- Once active, this transition has no edge back to Pending or to a second provider invocation.
inductive Stage {R : Root} {path : Site} (s : Sealed R path) (F : Frame)
    (h : badRoof (bracket F) = true) : Type where
  | pending : PendingNat s F → Stage s F h
  | active : Frontier s F h → Stage s F h

def advance {R : Root} {path : Site} {s : Sealed R path} {F : Frame}
    {h : badRoof (bracket F) = true} : Stage s F h → Stage s F h
  | .pending d => .active (.boot (serveNat d))
  | .active f => .active f.next

theorem activateOnce {R : Root} {path : Site} {s : Sealed R path} {F : Frame}
    {h : badRoof (bracket F) = true} (d : PendingNat s F) :
    advance (.pending d : Stage s F h) = .active (.boot (serveNat d)) := rfl

theorem next_keeps_actual_install {R : Root} {path : Site} {s : Sealed R path} {F : Frame}
    {h : badRoof (bracket F) = true} (f : Frontier s F h) :
    f.next.original = f.original ∧
      f.next.tick = f.tick+1 ∧ f.next.current = nextBadState f.current :=
  ⟨rfl,rfl,rfl⟩


theorem wellIterate {k : Nat} (s : BadState k) (good : well k (bracket s.1) = true)
    (n : Nat) : well k (bracket (iterateBad s n).1) = true := by
  induction n with
  | zero => exact good
  | succ n ih =>
      exact StockReadyAll.badNext_well (iterateBad s n).2.val (iterateBad s n).2.property ih

theorem Frontier.well {R : Root} {path : Site} {s : Sealed R path} {F : Frame}
    {h : badRoof (bracket F) = true} (f : Frontier s F h) :
    RichGentzen.well s.request.context.length (bracket f.current.1) = true := by
  rw [f.lineage]
  apply wellIterate
  change RichGentzen.well s.request.context.length (bracket F) = true
  rw [f.original.roof]
  exact (Bool.and_eq_true_iff.mp f.original.checked).1

#print axioms Frontier.well

#print axioms serveNat
#print axioms Frontier.next
#print axioms next_keeps_actual_install


namespace Chronology

-- Edges carry the actual (deterministic) dependent badNext result.
-- This is not an independent erased tape checker or a claim about Native.
inductive ActualPrefix {k : Nat} (s : BadState k) : Nat → BadState k → Prop where
  | nil : ActualPrefix s 0 s
  | next {n : Nat} {a b : BadState k} : ActualPrefix s n a →
      nextBadState a = b → ActualPrefix s (n+1) b

theorem iteration {k : Nat} (s : BadState k) (n : Nat) : ActualPrefix s n (iterateBad s n) := by
  induction n with
  | zero => exact .nil
  | succ n ih => exact .next ih rfl

theorem Frontier.actual {R : Root} {path : Site} {s : Sealed R path} {F : Frame}
    {h : badRoof (bracket F) = true} (f : Frontier s F h) :
    ActualPrefix (startSelectedBad f.original h) f.tick f.current := by
  rw [f.lineage]
  exact iteration _ _

#print axioms Frontier.actual
end Chronology

namespace Smoke
open StockIndexedCutTree (Role)

def root0 : Root := ⟨Ctx.empty 2,.eqRefl .nat (.num .zero)⟩
def row0 : Signed := neg (.equality .nat .zero .zero)
def req0 : Request :=
  ⟨root0,[],[],[],Ctx.empty 2,.eqRefl .nat (.num .zero),
    ⟨[],[Fm.eq .nat (.num .zero) (.num .zero)]⟩,
    [⟨0,.result,.right 0,row0⟩],[row0]⟩
def source0 : Sealed root0 [] := ⟨req0,by decide⟩
def scope0 : Frame := [⟨(⟨[],[0]⟩ : Role),row0⟩]
def pending0 : PendingNat source0 scope0 :=
  ⟨rfl,.zero,rfl,by decide,by decide,by decide,
    by intro i used; simp [StockScopedNumber.uses] at used,
    ⟨0,rfl⟩⟩

-- Proving readiness does not run the draw or assume its already installed tree.
example : (construct source0 StockAllTheoryDirect.knownTheory).isSome = true :=
  pending0.produces
example : (serveNat pending0).code.erase = (serveNat pending0).reply.proof :=
  (serveNat pending0).exactLiteral
end Smoke

end StockDeferredReadyAll
