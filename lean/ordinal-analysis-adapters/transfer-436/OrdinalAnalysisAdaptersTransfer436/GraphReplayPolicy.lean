import OrdinalAnalysisAdaptersTransfer436.GraphReplay
import OrdinalAnalysis.Capability.SourceTransport
import OrdinalAnalysis.Adapters

/-! A proper policy on the original interactive physical replay target.
Its source is a legal replay request, not a proof or contradiction.
It preserves every numerical reply and the existence of a quiet step,
while deleting legal nonzero private choices. -/
set_option autoImplicit false
namespace OrdinalAnalysisAdapters436.GraphReplay
open OrdinalAnalysis OrdinalAnalysis.Operational Capability.Reduction
open Aperture.KB (Word)
open Aperture.Graded (start clock clockLabel)
open StockSponsor.Graph

def replaySource (g d : Nat) : TransportSource sig where
  Proof := Word
  Judgment := GState
  admitted := (target g d).source
  contradiction := (target g d).contradiction
  infer := (target g d).infer
  normal := (target g d).normal
  ordinaryWitness := (target g d).ordinaryWitness

def replayTranslation (g d : Nat) : SourceTranslation (replaySource g d) := ⟨id,id⟩

def privateDigit (h : Word) : Nat := gateWord[h.length]?.getD 0

def replayPolicy : RuntimePolicy sig where
  allow h l := match l with
    | .quiet a => a == privateDigit h
    | .answer _ _ => true

theorem physicalReplyRetention (g d : Nat) :
    PolicyReplyRetention (replaySource g d) (target g d) (machine g d)
      (replayTranslation g d) replayPolicy := by
  intro p x port n h hi hw hl
  rfl

theorem physicalQuietRetention (g d : Nat) :
    PolicyQuietRetention (replaySource g d) (target g d) (machine g d)
      (replayTranslation g d) replayPolicy := by
  intro p x hp hi h
  obtain ⟨a,y,b,op,k,digit,hit,hl,hy⟩ := h
  refine ⟨privateDigit x,x++[privateDigit x],⟨b,op,k,privateDigit x,hit,?_,rfl⟩,?_⟩
  · cases op <;> simp_all [clockLabel]
  · change (privateDigit x == privateDigit x) = true
    exact beq_self_eq_true _


/-- Actual initial legal replay state and legal private digit one, deleted
by this policy. This is not a restriction of an already impossible step. -/
theorem deletesPrivate (g d : Nat) :
    (replaySource g d).admitted [] ∧ (machine g d).invariant [] [] ∧
    (target g d).step [] (.quiet 1) [1] ∧
    replayPolicy.allow [] (.quiet 1) = false := by
  refine ⟨rfl,⟨List.prefix_refl _,rfl⟩,?_,rfl⟩
  exact ⟨_,.launch,[],1,rfl,rfl,rfl⟩

/-- The usual explicit gate word is reached by actual quiet moves
of this target. Each move is also selected by replayPolicy. -/
theorem gateRoute (g d : Nat) :
    Trace (target g (d+1)) [] (gateWord.map Label.quiet) gateWord := by
  unfold gateWord
  simp only [List.map_cons, List.map_nil]
  refine Trace.cons (y := [2]) ?_ ?_
  · exact ⟨_,_,_,2,rfl,rfl,rfl⟩
  refine Trace.cons (y := [2, 2]) ?_ ?_
  · exact ⟨_,_,_,2,rfl,rfl,rfl⟩
  refine Trace.cons (y := [2, 2, 0]) ?_ ?_
  · exact ⟨_,_,_,0,rfl,rfl,rfl⟩
  refine Trace.cons (y := [2, 2, 0, 0]) ?_ ?_
  · exact ⟨_,_,_,0,rfl,rfl,rfl⟩
  refine Trace.cons (y := [2, 2, 0, 0, 1]) ?_ ?_
  · exact ⟨_,_,_,1,rfl,rfl,rfl⟩
  refine Trace.cons (y := [2, 2, 0, 0, 1, 0]) ?_ ?_
  · exact ⟨_,_,_,0,rfl,rfl,rfl⟩
  refine Trace.cons (y := [2, 2, 0, 0, 1, 0, 0]) ?_ ?_
  · exact ⟨_,_,_,0,rfl,rfl,rfl⟩
  refine Trace.cons (y := [2, 2, 0, 0, 1, 0, 0, 0]) ?_ ?_
  · exact ⟨_,_,_,0,rfl,rfl,rfl⟩
  refine Trace.cons (y := [2, 2, 0, 0, 1, 0, 0, 0, 0]) ?_ ?_
  · exact ⟨_,_,_,0,rfl,rfl,rfl⟩
  refine Trace.cons (y := [2, 2, 0, 0, 1, 0, 0, 0, 0, 0]) ?_ ?_
  · exact ⟨_,_,_,0,rfl,rfl,rfl⟩
  refine Trace.cons (y := [2, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0]) ?_ ?_
  · exact ⟨_,_,_,0,rfl,rfl,rfl⟩
  exact Trace.nil _

theorem gateRouteAllowed :
    ∀ i : Fin gateWord.length, replayPolicy.allow (gateWord.take i.val)
      (.quiet (gateWord[i])) = true := by
  intro i
  simp only [replayPolicy, privateDigit, List.length_take, Nat.min_eq_left (Nat.le_of_lt i.isLt)]
  simp

/-- The original gate is genuinely reachable in the replay invariant,
and every numerical answer gives an actual retained transition. -/
theorem retainsLiveAnswers (g d : Nat) :
    (replaySource g (d+1)).admitted [] ∧
    (machine g (d+1)).invariant [] gateWord ∧
    (target g (d+1)).waiting gateWord gateWord ∧
    ∀ a, (target g (d+1)).legalReply gateWord gateWord a ∧
      (target g (d+1)).step gateWord (.answer gateWord a) (gateWord++[a]) ∧
      replayPolicy.allow gateWord (.answer gateWord a) = true := by
  obtain ⟨hi,hw,_⟩ := liveLimit g d
  refine ⟨rfl,hi,hw,fun a=>⟨hw,?_,rfl⟩⟩
  obtain ⟨_,⟨port⟩⟩ := hw
  exact answer g (d+1) port a

theorem twoRetainedReplies (g d : Nat) :
    (target g (d+1)).legalReply gateWord gateWord 0 ∧
    (target g (d+1)).legalReply gateWord gateWord 1 ∧
    (target g (d+1)).step gateWord (.answer gateWord 0) (gateWord++[0]) ∧
    (target g (d+1)).step gateWord (.answer gateWord 1) (gateWord++[1]) ∧
    replayPolicy.allow gateWord (.answer gateWord 0) = true ∧
    replayPolicy.allow gateWord (.answer gateWord 1) = true ∧
    gateWord++[0] ≠ gateWord++[1] := by
  have h := (retainsLiveAnswers g d).2.2.2
  exact ⟨(h 0).1,(h 1).1,(h 0).2.1,(h 1).2.1,(h 0).2.2,(h 1).2.2,by decide⟩

structure ReplayPolicyProfileData where
  grade : Nat
  depth : Nat

def replayPolicyProfileKey : OrdinalAnalysis.Adapters.AdapterKey :=
  ⟨"graded physical graph replay", "retained numerical replies and selected private digits", none⟩

def replayPolicyProfile (g d : Nat) :
    OrdinalAnalysis.Adapters.Profile replayPolicyProfileKey ReplayPolicyProfileData :=
  ⟨⟨g,d⟩⟩

@[instance_reducible] def replyRetentionWitness (g d : Nat) :
    OrdinalAnalysis.Adapters.Provides (replayPolicyProfile g d) (fun a =>
      PolicyReplyRetention (replaySource a.grade a.depth) (target a.grade a.depth)
        (machine a.grade a.depth) (replayTranslation a.grade a.depth) replayPolicy) :=
  OrdinalAnalysis.Adapters.provide _ _ (physicalReplyRetention g d)

@[instance_reducible] def quietRetentionWitness (g d : Nat) :
    OrdinalAnalysis.Adapters.Provides (replayPolicyProfile g d) (fun a =>
      PolicyQuietRetention (replaySource a.grade a.depth) (target a.grade a.depth)
        (machine a.grade a.depth) (replayTranslation a.grade a.depth) replayPolicy) :=
  OrdinalAnalysis.Adapters.provide _ _ (physicalQuietRetention g d)

#print axioms replyRetentionWitness
#print axioms quietRetentionWitness
#print axioms physicalReplyRetention
#print axioms physicalQuietRetention
#print axioms deletesPrivate
#print axioms gateRoute
#print axioms gateRouteAllowed
#print axioms retainsLiveAnswers
#print axioms twoRetainedReplies
end OrdinalAnalysisAdapters436.GraphReplay
