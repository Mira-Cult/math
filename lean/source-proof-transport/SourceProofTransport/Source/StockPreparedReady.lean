import SourceProofTransport.Source.StockKnownNatReflTotal
import SourceProofTransport.Indexed.StockIndexedCutTreeLift
import SourceProofTransport.Source.StockReadyAllPacket

/-! A checked strict-provider literal is imported at exactly its
given proof bracket. The proof-only annotation is not a recovery
algorithm for erased original/live source occurrence identities. -/
namespace StockPreparedReady
open Z3Source RichGentzen RichGentzen.Signed RichGentzen.Internal
open StockTheoryLeafEnvelope
open StockIndexedCutTree (Frame bracket)
open StockIndexedCutTree.Full
open StockReadyAll

theorem embedAudit {k : Nat} {C : Br} {p : Tree} (h : p.audit k C = true) :
    (StockLogicalBase.embed p).audit k C = true := by
  change (well k C && (StockLogicalBase.embed p).check k C) = true
  rw [StockLogicalBase.embed_check]
  exact h

structure Import (k : Nat) (F : Frame) (out : CutTree) where
  typed : ITree k F
  original : typed.erase = out
  ready : readyExec typed (Env.seed F).packet = some (kickoff typed)

def install {k : Nat} {F : Frame} {t : Tree} (h : t.audit k (bracket F) = true) : 
    Import k F (StockLogicalBase.embed t) := by
  have h' := Bool.and_eq_true_iff.mp (embedAudit h)
  let p := Lift.annotateTree k F [] (StockLogicalBase.embed t) h'.2
  exact ⟨p.val,p.property,kickoff_checked p.val⟩

/-- Policy selection, acceptance, ordered roof, exact imported material
and initial checker agreement are consequences for the same literal. -/
theorem readyFromProvider {R : Root} {path : Site} (s : Sealed R path) {F : Frame}
    (roof : bracket F = s.request.target)
    {t : Tree} (ha : t.audit s.request.context.length s.request.target = true)
    (hp : StockAllTheoryDirect.knownTheory s.request = some ⟨s.request,StockLogicalBase.embed t⟩) :
    construct s StockAllTheoryDirect.knownTheory =
      some ⟨s.request,StockLogicalBase.embed t⟩ ∧
    Nonempty (Import s.request.context.length F (StockLogicalBase.embed t)) := by
  have check := embedAudit ha
  refine ⟨?_,⟨install (by rwa [roof])⟩⟩
  simp [construct,hp,accept,check]

/-- Nat EqRefl special case: no provider success or material proof is
assumed; readiness arises from the actually constructed proof. -/
theorem natRefl {R : Root} {path : Site} (s : Sealed R path) {F : Frame}
    (roof : bracket F = s.request.target) (t : NumTm)
    (rule : s.request.rule = .eqRefl .nat (.num t))
    (hk : 1 < s.request.context.length)
    (wf : t.wf s.request.context = true)
    (hb : well s.request.context.length s.request.target = true)
    (rows : ∀ i ∈ StockScopedNumber.uses t,
      s.request.target[i]? = some (pos (.number (nominal s.request.scope .nat i))))
    (slot : ∃ ix, StockTheoryRelationAdapters.physical s.request (.right 0)
      (neg (.equality .nat (RichGentzen.num (nominal s.request.scope) t)
        (RichGentzen.num (nominal s.request.scope) t))) = some ix) :
    ∃ p, p.audit s.request.context.length s.request.target = true ∧
      construct s StockAllTheoryDirect.knownTheory =
        some ⟨s.request,StockLogicalBase.embed p⟩ ∧
      Nonempty (Import s.request.context.length F (StockLogicalBase.embed p)) := by
  obtain ⟨p,hp,hk⟩ := StockKnownNatReflTotal.knownSome s t rule hk wf hb rows slot
  exact ⟨p,hp,readyFromProvider s roof hp hk⟩

/-- Executable initialization uses the actual selected provider result.
The proof fields preserve the full frame and exact installed literal. -/
structure Installed (s : Sealed R path) (K : Kit) (F : Frame) where
  reply : Reply
  selected : construct s K = some reply
  checked : reply.proof.audit s.request.context.length s.request.target = true
  machine : Import s.request.context.length F reply.proof

def prepareStart {R : Root} {path : Site} (s : Sealed R path) (K : Kit) (F : Frame)
    (roof : bracket F = s.request.target) : Option (Installed s K F) :=
  match hs : construct s K with
  | none => none
  | some a =>
    if verified : a.proof.audit s.request.context.length s.request.target = true then
      let p := Lift.annotateTree s.request.context.length F [] a.proof
        (by rw [roof]; exact (Bool.and_eq_true_iff.mp verified).2)
      some ⟨a,hs,verified,⟨p.val,p.property,kickoff_checked p.val⟩⟩
    else none

theorem constructAudit {R : Root} {path : Site} {s : Sealed R path} {K : Kit}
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

theorem prepareStartIff {R : Root} {path : Site} (s : Sealed R path) (K : Kit)
    (F : Frame) (roof : bracket F = s.request.target) :
    (prepareStart s K F roof).isSome = (construct s K).isSome := by
  unfold prepareStart
  split
  · rename_i h
    simp [h]
  · rename_i a h
    simp [h,constructAudit h]

/-- The computed entry point does not refuse an admitted Nat EqRefl.
The literal and Ready seed are the same installed result. -/
theorem natReflStarts {R : Root} {path : Site} (s : Sealed R path) (F : Frame)
    (roof : bracket F = s.request.target) (t : NumTm)
    (rule : s.request.rule = .eqRefl .nat (.num t))
    (hk : 1 < s.request.context.length)
    (wf : t.wf s.request.context = true)
    (hb : well s.request.context.length s.request.target = true)
    (rows : ∀ i ∈ StockScopedNumber.uses t,
      s.request.target[i]? = some (pos (.number (nominal s.request.scope .nat i))))
    (slot : ∃ ix, StockTheoryRelationAdapters.physical s.request (.right 0)
      (neg (.equality .nat (RichGentzen.num (nominal s.request.scope) t)
        (RichGentzen.num (nominal s.request.scope) t))) = some ix) :
    (prepareStart s StockAllTheoryDirect.knownTheory F roof).isSome = true := by
  obtain ⟨p,_,served,_⟩ := natRefl s roof t rule hk wf hb rows slot
  rw [prepareStartIff,served]
  rfl

end StockPreparedReady
