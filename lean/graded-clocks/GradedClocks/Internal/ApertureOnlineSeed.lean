import GradedClocks.Internal.ApertureReadTerm

namespace Aperture.Pure.Online
open Syntax (Proper)
variable {e : Test} (L : Library e)

-- One free variable, the abstract oracle. Its state representation and
-- behavior are quantified here, before choosing the checked implementation.
structure Witness (q : Addressed.Query) where
  term : S
  typed : CBV [Read] term Comp
  realizes : ∀ st op r, Service st op r →
    Yields term (extend r Value.free) (Computes st (interpret op q))

-- λn σ. read (succ n) σ (λ_ τ. id)
def force : S := .lam (.lam (.app
  (.app (.app (.var 2) (.app L.succ.term (.var 1))) (.var 0))
  (.lam (.lam (.lam (.var 0))))))

def forceTyped : CBV [Read] (force L) Reply :=
  .lam (.lam (.app (a := Reply)
    (.app (a := N) (.app (a := N) (.var rfl) (.app (a := N) (L.succ.typed _) (.var rfl)))
      (.var rfl))
    (.lam (.lam (.lam (.var rfl))))))

theorem forceOK {ρ : Locals} (hr : Service L.st (ask e) (ρ 0)) :
    Yields (force L) ρ (Replies L.st (finish e)) := by
  apply lam
  intro i v hi k t post
  apply Runs.beta
  apply Runs.lam
  apply post
  intro p σ hp
  apply Runs.beta
  apply Runs.app
  apply Runs.app
  apply Runs.app
  apply Runs.var
  apply Runs.arg
  apply Runs.app
  apply L.succ.sound
  intro s hs
  apply Runs.arg
  apply Runs.var
  apply Runs.fn
  apply hs i v hi
  intro w hw
  apply Runs.fn
  apply hr _ w hw
  intro f hf
  apply Runs.arg
  apply Runs.var
  apply Runs.fn
  apply hf p σ hp
  intro g hg
  apply Runs.arg
  apply Runs.lam
  apply Runs.fn
  apply hg _ (fun _ _ => .leaf)
  intro j x hx l u h
  apply Runs.beta
  apply Runs.lam
  apply h
  intro q τ hτ
  exact .beta (.lam .done)

variable {q : Addressed.Query} (w : Witness q)

def seedTerm (m : S) : S :=
  .app (.lam (.app (.app m L.empty.term) (force L))) (read L)

def seedTyped {m} (d : CBV [Read] m Comp) : CBV [] (seedTerm L m) I :=
  .app (a := Read) (.lam (.app (a := Reply)
    (.app (a := N) d (L.empty.typed _)) (forceTyped L))) (readTyped L _)

def seed := seedTerm L w.term

def typed : CBV [] (seed L w) I := seedTyped L w.typed

theorem runs : Runs (start (seed L w)) (Cache.reader e q []) := by
  rw [← interpreted]
  apply Runs.app
  apply Runs.lam
  apply Runs.arg
  apply readOK L
  intro r hr
  apply Runs.fn
  apply Runs.beta
  apply Runs.app
  apply Runs.app
  apply w.realizes L.st _ r hr
  intro f hf
  apply Runs.arg
  apply L.empty.sound
  intro σ hσ
  apply Runs.fn
  apply hf [] σ hσ
  intro g hg
  apply Runs.arg
  apply forceOK L hr
  intro a ha
  exact .fn (hg a _ ha)

theorem exactFork (t : Obs) :
    Sees (Pure.seed (seed L w)) t ↔ t = Cache.reader e q [] :=
  ⟨fun obs => obs.unique (unpulsed (runs L w)),fun h => h.symm ▸ unpulsed (runs L w)⟩

end Aperture.Pure.Online
