import OperationalController.Physical.WindowCore
import OperationalCommon.WODriven.StockSponsorLiveWODriven
import OperationalCommon.WOOrder.StockSponsorLiveWOOrder
/-! Actual historical all-reply Motor state and local price, with only
the existence part of the execution-tree proof required for the driver. -/
namespace StockSponsor.Live.WOEditor
open Z3Source Aperture
open Aperture.Bridge (PR test)

open Tier.Source
open StockInferVisitBound (nodes)
open StockTheoryLeafEnvelope (Root)
open StockIndexedSourceScopedRoute (lookupScope)

namespace Direct

variable {k : Nat} {s : Source k} {c : Cursor}
open Aperture.Graded (prefixOf)
open Aperture.Graded.Wide (literal)
open StockSponsor.Graph (Legal)
open Machine (online SampleOf answer site price charge body)
variable {o : Descent.Stream} {m : Nat} {x y : SampleOf s.reader}

namespace Terminal
open Reserve (Event Job)

open Reserve.Job (Paid events tick)
variable {n a b : Nat} {w : Z3Source.Site} {q : Pf} {u v : Mixed} {t : Z3Source.Seq}

open Descent (descent Order)
open Machine (StateOf Driven)
variable {r d D R : Tree Nat} {A : State s} {j : Duty} {E : Order}

def asks : State s → Option Nat
  | .reader z => site z.core
  | .work .. => none

inductive Plays (s : Source k) : State s → Tree Nat → Tree Nat → Prop where
  | stop {z : State s} {q : Pf} {t : Mixed} :
      outputAt z = some (q,t) → (∀ o, advance s o z = none) → Plays s z .leaf .leaf
  | silent {z y : State s} {v r : Tree Nat} :
      asks z = none → (∀ o, advance s o z = some y) →
      Plays s y v r → Plays s z v (.node fun _ => r)
  | get {z : State s} {j : Nat} {y : Nat → State s} {v r : Nat → Tree Nat} :
      asks z = some j → (∀ o, advance s o z = some (y (o j))) →
      (∀ a, Plays s (y a) (v a) (r a)) → Plays s z (.node v) (.node r)


theorem afterHaltCore (x : SampleOf s.reader) (p : Paid (depth s) j (some (q,u))) :
    ∃ R, Plays s (.work x j) .leaf R := by
  generalize e : some (q,u) = z at p
  induction p with
  | done => cases e; exact ⟨_,.stop rfl fun _ => rfl⟩
  | due _ _ _ ih =>
    obtain ⟨R,h⟩ := ih e
    exact ⟨_,.silent rfl (fun _ => rfl) h⟩
theorem discharge (s : Source k) (x : SampleOf s.reader) (e : answer x.core = some (n,a,b))
    (bad : test s.code b a ≠ 1) :
    ∃ z, Plays s (.reader x) .leaf z := by
  obtain ⟨q,_,_,u,_⟩ := Tile.terminal s.level s.code n a b bad
  have p := Reserve.Workshop.funded s.code n a b
  rw [u] at p
  have h := p.seq (k := mount s x.saved.reverse) (Job.paidEmit (Reserve.Workshop.budget s.code)
    .install (fun _ => some (_,installed s x.saved.reverse (close s.code n a b q))))
  have y : Paid (depth s) (prepare s x.saved.reverse n a b)
      (some (_,installed s x.saved.reverse (close s.code n a b q))) := h
  obtain ⟨R,z⟩ := afterHaltCore x y
  exact ⟨_,.silent (show site _ = none from (stop e (body s.reader) (fun _ => 0)).2)
    (fun _ => by rw [advance,e]) z⟩


variable {z : StateOf s.reader}
theorem completeCore (h : Driven s.reader (body s.reader) z d r) (l : Z3Source.Site) :
    ∃ R, Plays s (.reader ⟨z,l⟩) d R := by
  induction h generalizing l with
  | @done v w n a b e =>
    exact discharge (n := n) s ⟨⟨.run v [],.edge n a b,w⟩,l⟩ rfl e.bad
  | @privateStep v w op c r d t a _ ih =>
    have p := Machine.privateMove (b := body s.reader) (v := v) (l := w) a c r
    have u := Machine.noSite (fun e => p.active (.inl e))
    obtain ⟨R,z⟩ := ih l
    refine ⟨_,.silent u ?_ z⟩
    intro o
    rw [advance,show answer ⟨.run v (op::w),c,r⟩ = none from rfl]
    simp only [Machine.request,u,Machine.reply,p.move,Option.map_some]
  | @ask v w f c r d t _ a ih =>
    obtain ⟨R,z⟩ := Classical.skolem.mp (fun n => ih n (n::l))
    exact ⟨.node R,.get (j := c.index) rfl (fun _ => rfl) z⟩

open Levels.Widths (widths bare characterized)
open Batch (encode)
open KB (pack)
open Machine (Hit grade width Frame)
variable {B : State s}
def localMark : State s → Nat
  | .reader z => Machine.localPrice z.core
  | .work _ j => encode 2 (pack (Reserve.code (depth s+1) (Job.ticket j)))

inductive Covered (s : Source k) : State s → Prop where
  | reading {x : SampleOf s.reader} : Hit (k-2) x.core → Covered s (.reader x)
  | terminal {x : SampleOf s.reader} {j : Duty} {r : Option (Pf × Mixed)} :
      Paid (depth s) j r → Covered s (.work x j)

theorem nextFrame {m : Nat} (e : Hit (k-2) x.core)
    (l : Machine.tick (body s.reader) x.core m = some y.core) :
    Covered s (.reader y) ∧ test (bare (k-2))
      (localMark (.reader y : State s)) (localMark (.reader x : State s)) = 1 := by
  obtain ⟨a,_⟩ := e.step (Machine.gradeOK _) l
  exact ⟨.reading a, (Machine.localCompare _ _ _).trans
    (Machine.decrease (Machine.gradeOK _) e l).2.2⟩

theorem Covered.localStep (r : Covered s A) (u : advance s o A = some B) :
    Covered s B ∧ test (bare (k-2)) (localMark B) (localMark A) = 1 := by
  cases r with
  | @reading x h =>
    rw [advance] at u
    cases a : answer x.core with
    | some ans =>
      obtain ⟨n,a',b⟩ := ans
      rw [a] at u
      cases u
      have p := (Reserve.Workshop.funded s.code n a' b).seq
        (k := mount s x.saved.reverse)
        (show Paid (Reserve.Workshop.budget s.code)
          (mount s x.saved.reverse (Tile.emitProof s.code n a' b)) _ from Job.paidEmit _ _ _)
      refine ⟨.terminal p,?_⟩
      rw [localMark,localMark,Machine.localPrice,Levels.Widths.compareAt]
      exact ite_eq_left (room s.reader)
    | none =>
      rw [a] at u
      unfold Machine.request at u
      cases b : site x.core with
      | none =>
        simp only [b,Machine.reply,Option.map_eq_some_iff] at u
        obtain ⟨y,⟨z,d,rfl⟩,rfl⟩ := u
        exact nextFrame h d
      | some l =>
        simp only [b,Machine.reply,Option.map_eq_some_iff] at u
        obtain ⟨y,⟨z,d,rfl⟩,rfl⟩ := u
        exact nextFrame h d
  | @terminal x j _ p =>
    rw [advance] at u
    obtain ⟨⟨e,t⟩,m,rfl⟩ := Option.map_eq_some_iff.mp u
    obtain ⟨v,_,l⟩ := p.step m (k-2)
    refine ⟨.terminal v,?_⟩
    rw [localMark,localMark,Levels.Widths.compareAt,ite_eq_right (Nat.lt_irrefl _),
      ite_eq_left rfl,←Graded.Wide.fullSlice]
    exact l


def beginAt (s : Source k) : State s := .reader ⟨Machine.initial _ _,[]⟩
theorem realizationCore (s : Source k) :
    ∃ r, Plays s (beginAt s) (Target.tree s.reader false) r :=
  completeCore (Machine.driven s.level s.reader) []

#print axioms realizationCore
#print axioms Covered.localStep
end Terminal
end Direct
end StockSponsor.Live.WOEditor

namespace StockSponsor.Live.Gentzen
open Aperture
open Aperture.Bridge (test)
open Aperture.Graded.Wide (fullSlice)
open Aperture.Levels.Widths (widths bare characterized compareAt)
open Aperture.KB (pack before Word)
open Graph (Legal index)
namespace Mark
variable {g : Nat}
theorem within (y x : Mark g) : y.Lower x ↔ (widths g).lt y.localCode x.localCode := by
  rw [←Levels.character (characterized _) _ _,localCode,localCode,compareAt]
  by_cases h : y.width = x.width
  · simp only [h,Nat.lt_irrefl,ite_false,ite_true]
    rw [←fullSlice]
    unfold Lower code
    rw [h]
    rfl
  · rw [external]
    simp [before,h]


end Mark
end StockSponsor.Live.Gentzen
set_option autoImplicit false
namespace StockSponsor.Live.Gentzen
open Aperture
open WOEditor.Direct (Source)
open WOEditor.Direct.Terminal
open WOEditor
open WOEditor.Direct.Terminal renaming advance → physical
open Descent (Stream)

variable {k : Nat} {s : Source k}

/-- Both invariants erase. The live state is exactly the existing control. -/
def LiveAt (s : Source k) (u : Direct.Terminal.State s) := Covered s u ∧ ∃ a b, Plays s u a b

abbrev Motor (s : Source k) := Subtype (LiveAt s)

namespace Motor

def start (s : Source k) : Motor s :=
  ⟨beginAt s,.reading (Machine.start s.level s.reader (fun _ => 0)).hit,by
    obtain ⟨_,h⟩ := realizationCore s
    exact ⟨_,_,h⟩⟩

def slot : Direct.Terminal.State s → Nat
  | .reader _ => Machine.width s.reader
  | .work .. => 2

def word : Direct.Terminal.State s → KB.Word
  | .reader z => z.core.word
  | .work _ j => Reserve.code (depth s+1) (Reserve.Job.ticket j)

theorem legal (x : Motor s) :
    Graph.Legal (Graph.index (k-2) (slot x.val) (word x.val)) := by
  obtain ⟨u,h,_⟩ := x
  cases h with
  | reading a => exact Graph.live (g:=k-2) (d:=Machine.width s.reader) a
  | terminal p => exact p.legal (k-2)

def mark (x : Motor s) : Mark (k-2) := ⟨slot x.val,word x.val,x.legal⟩

theorem raw (x : Motor s) : x.mark.code = priceOf s x.val := by
  obtain ⟨u,_⟩ := x
  cases u <;> rfl

theorem localEq (x : Motor s) : x.mark.localCode = localMark x.val := by
  obtain ⟨u,_⟩ := x
  cases u <;> rfl

theorem reserve (x : Motor s) : 2 ≤ x.mark.width := by
  change 2 ≤ slot x.val
  cases x.val with
  | reader => exact Nat.le_of_lt (room _)
  | work => exact Nat.le_refl _

variable {x y : Motor s} {z : Direct.Terminal.State s} {o : Stream} {j : Nat}

def move (x : Motor s) {z : Direct.Terminal.State s} {o : Stream}
    (h : physical s o x.val = some z) : Motor s :=
  ⟨z,(x.property.1.localStep h).1,by
    obtain ⟨a,b,u⟩ := x.property.2
    generalize x.val = t at h u
    cases u with
    | stop _ e => rw [e] at h; contradiction
    | silent _ e p => rw [e] at h; cases h; exact ⟨_,_,p⟩
    | get _ e p => rw [e] at h; cases h; exact ⟨_,_,p _⟩⟩

theorem drops (h : physical s o x.val = some y.val) : y.mark.Lower x.mark := by
  rw [Mark.within,localEq,localEq]
  exact (Levels.character (Levels.Widths.characterized _) _ _).mp (x.property.1.localStep h).2

theorem ext (e : x.val = y.val) : x = y := by
  exact Subtype.ext e

theorem available (e : asks x.val = some j) (o : Stream) :
    (physical s o x.val).isSome := by
  obtain ⟨a,b,u⟩ := x.property.2
  generalize x.val = t at u e ⊢
  cases u with
  | stop d =>
    cases t with
    | reader => contradiction
    | work => contradiction
  | silent a => cases a.symm.trans e
  | get _ h => rw [h]; rfl

def answer (x : Motor s) {j : Nat} (e : asks x.val = some j) (n : Nat) : Motor s :=
  x.move (Option.some_get (available e (fun _ => n))).symm

theorem answered (e : asks x.val = some j) (o : Stream) :
    physical s o x.val = some (x.answer e (o j)).val := by
  have a : physical s (fun _ => o j) x.val = some (x.answer e (o j)).val :=
    (Option.some_get (available e (fun _ => o j))).symm
  rw [←a]
  clear a
  obtain ⟨d,r,u⟩ := x.property.2
  generalize x.val = t at u e ⊢
  cases u with
  | stop d => cases t <;> contradiction
  | silent a => cases a.symm.trans e
  | get g h => cases g.symm.trans e; rw [h,h]

theorem idle (e : asks x.val = none) (o : Stream) :
    physical s o x.val = physical s (fun _ => 0) x.val := by
  obtain ⟨d,r,u⟩ := x.property.2
  generalize x.val = t at u e ⊢
  cases u with
  | stop _ h | silent _ h => rw [h,h]
  | get a => cases a.symm.trans e

#print axioms raw
#print axioms drops
#print axioms answered
end Motor
end StockSponsor.Live.Gentzen
