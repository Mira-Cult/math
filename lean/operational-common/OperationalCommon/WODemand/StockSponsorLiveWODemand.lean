import OperationalCommon.WOSelected.StockSponsorLiveWOSelected


/-!
**Search terms** · literal input sequent packet ⊢ output, no new cut.
Authenticate both an arbitrary open derivation and its two-introduction
closed form. The same original closed proof enters Target.program.
-/
namespace StockSponsor.Live.WOEditor
open Z3Source Aperture
open Aperture.Bridge (PR test)

open Tier.Source
open StockInferVisitBound (nodes)
open StockTheoryLeafEnvelope (Root)
open StockIndexedSourceScopedRoute (lookupScope)

namespace Direct


structure Source (k : Nat) where
  level : 2 ≤ k
  code : PR 2
  proof : Pf
  checked : infer (context k) proof = some (Cursor.goal code .start)

variable {k : Nat} {s : Source k} {c : Cursor}

def Source.reader (s : Source k) : Target.Input k :=
  ⟨s.code,shell s.code s.proof,shellOK s.level _ s.checked⟩

def candidate : Z3Source.Seq → Option Fm
  | ⟨_,[a]⟩ => Decode.matrix? ⟨[],[.all .real (.imp packet a)]⟩
  | _ => none

def check (h : 2 ≤ k) (q : Pf) (p : PR 2) : Option (Source k) :=
  if a : infer (context k) q = some (Cursor.goal p .start) then some ⟨h,p,q,a⟩ else none

def read (k : Nat) (q : Pf) : Option (Source k) :=
  if h : 2 ≤ k then
    ((infer (context k) q).bind candidate).bind (fun r => check h q (Decode.extract r))
  else none

def closed (k : Nat) (q : Pf) : Option (Source k) := do
  let .allR _ _ _ (.impR r) := q | none
  let s ← read k r
  if s.reader.proof = q then some s else none

theorem openRead (s : Source k) : read k s.proof = some s := by
  have b : candidate (Cursor.goal s.code .start) = some (Formula.formula s.code) := rfl
  unfold read
  rw [dite_eq_left s.level]
  rw [s.checked,Option.bind_some,b,Option.bind_some,Decode.formula]
  unfold check
  rw [dite_eq_left s.checked]

theorem readOwn {q : Pf} (e : read k q = some s) : s.proof = q := by
  unfold read at e
  split at e
  · simp only [Option.bind_eq_some_iff] at e
    obtain ⟨_,_,h⟩ := e
    unfold check at h
    split at h
    · cases h; rfl
    · contradiction
  · contradiction

theorem closedRead (s : Source k) : closed k s.reader.proof = some s := by
  change (read k s.proof).bind (fun z => if z.reader.proof = s.reader.proof then some z else none) = _
  rw [openRead,Option.bind_some,ite_eq_left rfl]

theorem closedOwn {q : Pf} (e : closed k q = some s) : s.reader.proof = q := by
  unfold closed at e
  split at e
  · obtain ⟨_,_,p⟩ := Option.bind_eq_some_iff.mp e
    split at p
    · cases p; assumption
    · contradiction
  · contradiction

theorem actualSource (s : Source k) :
    Decode.compile k s.reader.proof = some s.reader ∧
    lookupScope ⟨Ctx.empty k,s.reader.proof⟩ [0,0] = some (context k,s.proof) ∧
    (∃ v, Pivot.Selected Pivot.small (context k) s.proof v) :=
  ⟨Decode.complete _,rfl,Pivot.premise s.checked⟩

/-- Only used for the proof of existence of an open input for a given
closed theorem. The operational compiler receives q itself. -/
theorem inhabited {p : PR 2} (h : 2 ≤ k) :
    (∃ q, infer (Ctx.empty k) q = some ⟨[],[sentence p]⟩) ↔
      ∃ q, infer (context k) q = some (Cursor.goal p .start) := by
  constructor
  · rintro ⟨q,a⟩
    exact ⟨knot ⟨p,q,a⟩,knotOK h _⟩
  · rintro ⟨q,a⟩
    exact ⟨shell p q,shellOK h p a⟩

end Direct

end StockSponsor.Live.WOEditor
