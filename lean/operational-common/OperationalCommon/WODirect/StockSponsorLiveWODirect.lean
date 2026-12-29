import OperationalCommon.WOPreserve.StockSponsorLiveWOPreserve
import OperationalCommon.WOZipper.StockSponsorLiveWOZipper


/-!
**Search terms** · live demand reductions directly on an arbitrary open
input, without a new pivot. The whole selected branch is replaced.
Unselected branches keep all their Stock premises.
-/
namespace StockSponsor.Live.WOEditor
open Z3Source Aperture
open Aperture.Bridge (PR test)

open Tier.Source
open StockInferVisitBound (nodes)
open StockTheoryLeafEnvelope (Root)
open StockIndexedSourceScopedRoute (lookupScope)

namespace Direct

variable {k : Nat} {s : Source k} {c : Cursor}

def pending (s : Source k) (c : Cursor) : Mixed := .stock (live s c)
def waiting (s : Source k) (c : Cursor) : Mixed := .spine c (.stock (hold s c))

def family (s : Source k) (c : Cursor) : Mixed :=
  .spine c (.omegaL c (fun n => pending s (c.read n)))

def leg (s : Source k) (c : Cursor) (j : Nat) (x : Mixed) : Mixed :=
  .spine c (.omegaL c (fun n => if j = n then x else pending s (c.read n)))

def plug (s : Source k) (c : Cursor) : Z3Source.Site → Mixed → Mixed
  | [], t => t
  | j::r, t => leg s c j (plug s (c.read j) r t)

inductive Check (s : Source k) : Mixed → Z3Source.Seq → Prop where
  | stock {q t} : infer (context k) q = some t → Check s (.stock q) t
  | witness {n x y} : test s.code y x ≠ 1 →
      Check s (.witness n x y) (Cursor.goal s.code (.edge n x y))
  | spine {c t} : Cursor.More s.code c → Check s t (c.hole s.code) →
      Check s (.spine c t) (c.goal s.code)
  | omegaL {c f} : Cursor.More s.code c →
      (∀ j, Check s (f j) ((c.read j).goal s.code)) →
      Check s (.omegaL c f) (c.hole s.code)

structure Open (s : Source k) (c : Cursor) : Prop where
  more : c.More s.code
  original : Copy s (live s c) c.pivot
  exposed : Copy s (showPort s c) (savedPath c)
  port : owned (context k) (showPort s c) c.holePath (hold s c)
  inside : Copy s (hold s c) (0::c.keepPath)
  checked : infer (context k) (hold s c) = some (c.hole s.code)
  children : ∀ j, Copy s (live s (c.read j)) (c.read j).pivot ∧
    infer (context k) (live s (c.read j)) =
      some ⟨(Cursor.cell c.index).subst .nat 0 (.num (Names.numeral j)) ::
        (c.side s.code).ant,(c.side s.code).suc⟩

theorem openedAt (a : c.More s.code) : Open s c := by
  refine ⟨a,startCopy _ _,portCopy _ _,?_,holdCopy _ _,holdOK _ _,?_⟩
  · unfold owned StockTheoryLeafEnvelope.seek
    rw [portOK]
    cases c <;> exact ⟨_,rfl,rfl,rfl,rfl,rfl⟩
  · intro j
    refine ⟨startCopy _ _,?_⟩
    rw [liveOK,Cursor.reply,Cursor.instantiateAt]
    rfl

structure Retire (s : Source k) (n x y : Nat) : Prop where
  original : Copy s (live s (.edge n x y)) (Cursor.pivot (.edge n x y))
  bad : test s.code y x ≠ 1
  result : Normal k (context k) (Cursor.goal s.code (.edge n x y)) .leaf
  ground : ∃ q, infer (Ctx.empty k) q = some ⟨[],[negated s.code x y]⟩ ∧
    infer (context k) (close s.code n x y q) = some (Cursor.goal s.code (.edge n x y))

inductive Edit (s : Source k) : Mixed → Mixed → Prop where
  | expose {a} : Open s a → Edit s (pending s a) (waiting s a)
  | replace {a} : Open s a → Edit s (waiting s a) (family s a)
  | finish {n x y} : Retire s n x y → Edit s (pending s (.edge n x y)) (.witness n x y)
  | under {a j p q} : Open s a → Edit s p q → Edit s (leg s a j p) (leg s a j q)

theorem showProof (s : Source k) (c : Cursor) :
    (pending s c).finite = some (live s c) ∧
    (waiting s c).finite = some (showPort s c) ∧
    infer (context k) (live s c) = some (c.goal s.code) ∧
    infer (context k) (showPort s c) = some (c.goal s.code) ∧
    nodes (showPort s c) = nodes (live s c) + 4 := by
  refine ⟨rfl,rfl,liveOK _ _,portOK _ _,?_⟩
  cases c <;> simp only [nodes,showPort,live,Cursor.request,hold,Cursor.trim] <;> omega

theorem changed {x y : Mixed} (e : Edit s x y) : x ≠ y := by
  induction e with
  | expose | finish => intro p; contradiction
  | replace => intro p; cases p
  | @under c j p q _ _ ih =>
    intro e
    have u := congrArg (fun t => Mixed.selected t [j]) e
    exact ih (by simpa only [leg,Mixed.selected,↓reduceIte,Option.some.injEq] using u)

theorem atLeg (s : Source k) (c : Cursor) (j : Nat) (t : Mixed) (n : Nat) :
    Mixed.selected (leg s c j t) [n] =
      some (if j = n then t else pending s (c.read n)) := by
  simp only [leg,Mixed.selected]

end Direct

end StockSponsor.Live.WOEditor
