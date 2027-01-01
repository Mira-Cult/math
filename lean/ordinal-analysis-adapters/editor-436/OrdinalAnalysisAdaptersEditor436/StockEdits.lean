import GuardedSequentEditor
import OrdinalAnalysis.Capability.Reduction

/-!
# Caller-directed Stock patch sessions
Search terms · selected source edit | local proof replacement | scoped zipper |
checked transition | judgment preservation

Each command supplies an address and a replacement to the published
`Patch.issue`, or closes the session. Selection records only actual changes.
Stopping means returning the current checked proof, even when cuts remain.
This interface gives no automatic strategy, paid physical run or normalization.
-/
set_option autoImplicit false
namespace OrdinalAnalysisAdaptersEditor436.StockEdits
open OrdinalAnalysis OrdinalAnalysis.Operational Capability.Reduction
open Z3Source GuardedSequentEditor.Patch
open StockSponsor.Live.Gentzen (Input)
open StockTheoryLeafEnvelope (Root)
open StockIndexedSourceScopedRoute (lookupScope)
open LaverNativeSourcePatch (extractPath fillPath pathCtx)

variable {k : Nat}

/-- A closed session permits no more commands. -/
inductive Session (k : Nat) where
  | live (i : Input k)
  | closed (i : Input k)

abbrev sig (k : Nat) : Signature where
  Source := Input k
  Judgment := Ctx × Seq
  Program := Root
  State := Session k
  View := Session k
  Arm := Option (Site × Pf)
  Port := Site
  Reply := Empty

def update : Session k → Label (sig k) → Option (Session k)
  | .closed _, _ => none
  | .live i, .quiet none => some (.closed i)
  | .live i, .quiet (some (a,r)) => (issue i a r).map fun e => .live e.after
  | .live _, .answer _ n => nomatch n

inductive Reached (p : Input k) : Session k → Prop
  | start : Reached p (.live p)
  | next {x y : Session k} {l : Label (sig k)} :
    Reached p x → update x l = some y → Reached p y

def judge (i : Input k) : Option (Ctx × Seq) :=
  (infer i.root.context i.root.original).map (i.root.context, ·)

theorem checked (i : Input k) : judge i = some (i.root.context,i.sequent) := by
  rw [judge,i.ok]
  rfl

def current : Session k → Input k
  | .live i | .closed i => i

def machine (k : Nat) : Machine (sig k) where
  compile i := i.root
  init := .live
  update := update
  view := id
  valid x := (judge (current x)).isSome
  invariant p x := Reached p x ∧ judge p = judge (current x)

/-- The authored occurrence must be replaced inside its original zipper,
with both local derivations accepted at the very same pushed context. -/
def replaces (i : Input k) (a : Site) (r : Pf) (j : Input k) : Prop :=
  i.root.original ≠ j.root.original ∧
  ∃ fs old q, extractPath i.root.original a = some (fs,old) ∧
    infer (pathCtx i.root.context fs) old = some q ∧
    infer (pathCtx i.root.context fs) r = some q ∧
    j.root = ⟨i.root.context,fillPath fs r⟩ ∧
    lookupScope j.root a = some (pathCtx i.root.context fs,r)

def cutAt (i : Input k) (a : Site) : Prop :=
  ∃ Γ b l r, lookupScope i.root a = some (Γ,Pf.cut b l r)

inductive Step : Session k → Label (sig k) → Session k → Prop
  | close (i : Input k) : Step (.live i) (.quiet none) (.closed i)
  | patch {i : Input k} {a : Site} {r : Pf} (e : Edit i a r) :
    Step (.live i) (.quiet (some (a,r))) (.live e.after)

def target (h : 1 < k) : Target (sig k) where
  source i := GuardedSequentEditor.Source.admit k i.root = some i
  contradiction i := i.sequent = ⟨[],[]⟩
  infer := judge
  ordinaryWitness :=
    let i : Input k := ⟨h,⟨Ctx.empty k,.botL⟩,by simp [Ctx.empty],⟨[.bot],[]⟩,rfl⟩
    ⟨i,_,GuardedSequentEditor.Source.admitted i,checked i⟩
  typed i z := GuardedSequentEditor.Source.admit k z = some i
  enters z x := ∃ i, z = i.root ∧ x = .live i
  step := Step
  waiting _ _ := False
  owns _ _ _ := False
  legalReply _ _ n := nomatch n
  consumed _ _ := False
  finished x i := x = .closed i
  belongs z x := ∃ p, p.root = z ∧ Reached p x
  edit i a j := ∃ r, replaces i a r j
  owed x a i := x = .live i ∧ cutAt i a
  normal p i := judge p = judge i ∧ ∀ a, ¬ cutAt i a
  observeEdit z x ls y a i j := ∃ p r, p.root = z ∧ Reached p x ∧
    x = .live i ∧ y = .live j ∧ ls = [.quiet (some (a,r))] ∧ replaces i a r j

def selected (p : Input k) (x : Session k) (a : Site) (i j : Input k) : Prop :=
  Reached p x ∧ x = .live i ∧ i.root.original ≠ j.root.original ∧
  ∃ r, update x (.quiet (some (a,r))) = some (.live j)

theorem issued {i j : Input k} {a : Site} {r : Pf} :
    update (.live i) (.quiet (some (a,r))) = some (.live j) ↔
      ∃ e : Edit i a r, j = e.after := by
  constructor
  · intro h
    obtain ⟨e,_,eq⟩ := Option.map_eq_some_iff.mp h
    exact ⟨e,(Session.live.inj eq).symm⟩
  · rintro ⟨e,rfl⟩
    rw [update,issueOfEdit e]
    rfl

theorem changed {i : Input k} {a : Site} {r : Pf} (e : Edit i a r)
    (ne : i.root.original ≠ e.after.root.original) : replaces i a r e.after :=
  ⟨ne,e.frames,e.old,e.premise,e.extracted,e.oldChecked,e.newChecked,rfl,e.afterLookup⟩

variable (h : 1 < k)

theorem actual : ActualSourceEdit (target h) selected := by
  rintro p x a i j ⟨_,rfl,ne,r,ok⟩
  obtain ⟨e,rfl⟩ := issued.mp ok
  exact ⟨r,changed e ne⟩

theorem judgment : EditJudgmentPreservation (target h) selected := by
  rintro p x a i j ⟨_,rfl,_,r,ok⟩
  obtain ⟨e,rfl⟩ := issued.mp ok
  exact ⟨_,checked i,checked e.after⟩

theorem preserved {p : Input k} {x : Session k} (hx : Reached p x) :
    judge p = judge (current x) := by
  induction hx with
  | start => rfl
  | @next x y l _ ok ih =>
    cases x with
    | closed => contradiction
    | live i =>
      cases l with
      | answer _ n => exact nomatch n
      | quiet cmd =>
        rcases cmd with _ | ⟨a,r⟩
        · cases ok
          exact ih
        · obtain ⟨e,_,rfl⟩ := Option.map_eq_some_iff.mp ok
          exact ih.trans ((checked i).trans (checked e.after).symm)

theorem scope (k : Nat) : EditScope (machine k) selected :=
  fun _ _ _ _ _ hs => ⟨hs.1, preserved hs.1⟩

theorem history : NonemptyEditHistory (target h) (machine k) selected := by
  rintro p x a i j ⟨reach,rfl,ne,r,ok⟩
  obtain ⟨e,rfl⟩ := issued.mp ok
  exact ⟨[.quiet (some (a,r))],.live e.after,by simp,
    .cons (Step.patch e) (.nil _),⟨Reached.next reach ok, preserved (Reached.next reach ok)⟩,
    p,r,rfl,reach,rfl,rfl,rfl,changed e ne⟩

theorem terminal : TerminalJudgmentPreserved (target h) (machine k) := by
  intro p x q hx done
  change x = Session.closed q at done
  subst x
  exact preserved hx.1

/-- Delete a cut at the first child of a weakening, then close. -/
theorem cutExample :
    ∃ i j : Input 2, selected i (.live i) [0] i j ∧
      j.root.original = .wkL .bot (.id .bot) ∧ Reached i (.closed j) := by
  let i : Input 2 := ⟨by decide,⟨Ctx.z2,.wkL .bot
    (.cut .bot (.wkR .bot (.id .bot)) (.wkL .bot (.id .bot)))⟩,
    rfl,⟨[.bot,.bot],[.bot]⟩,by decide⟩
  let j : Input 2 := ⟨by decide,⟨Ctx.z2,.wkL .bot (.id .bot)⟩,
    rfl,⟨[.bot,.bot],[.bot]⟩,by decide⟩
  have ok : update (.live i) (.quiet (some ([0],.id .bot))) = some (.live j) := rfl
  exact ⟨i,j,⟨.start,rfl,by decide,.id .bot,ok⟩,rfl,
    .next (l := .quiet none) (.next .start ok) rfl⟩

end OrdinalAnalysisAdaptersEditor436.StockEdits
