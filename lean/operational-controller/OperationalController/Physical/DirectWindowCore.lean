import OperationalController.Physical.ReceiptCore
/-! Original finite spine installation at an authenticated direct slot.
The exact old proof transformation, not an arbitrary replacement witness. -/
set_option autoImplicit false
namespace StockSponsor.Live.Gentzen.Trial
open Z3Source
open Aperture.Bridge (PR)
open WOEditor (firstBody secondBody thirdBody entry packet negated context
  instanceOK scope witnessOK entryOK packetOK)
open Aperture.Names (numeral)
open WOEditor.Direct (Source)
variable {k : Nat} {s : Source k}

def goal (s : Source k) : Z3Source.Seq := ⟨[packet],[WOEditor.output s.code]⟩

theorem emit (g : 2 ≤ k) (a : Fm) (n : Nat) {q : Pf} {xs ys : List Fm}
    (w : (Fm.ex .nat a).wf (context k) = true)
    (h : infer (context k) q = some ⟨xs,a.subst .nat 0 (.num (numeral n))::ys⟩) :
    infer (context k) (.exR .nat a (.num (numeral n)) q) =
      some ⟨xs,.ex .nat a::ys⟩ := by
  simp only [Fm.wf,Bool.and_eq_true] at w
  simp only [infer,w.1,w.2,witnessOK g,h,Bool.and_self,↓reduceIte]

theorem room (s : Source k) (i x : Nat) :
    (Fm.ex .nat (thirdBody s.code i x)).wf (context k) = true := by
  have a : (Fm.ex .nat (firstBody s.code)).wf (context k) = true := (scope s.level s.code).2
  have b : (Fm.ex .nat (secondBody s.code i)).wf (context k) = true := instanceOK s.level i a
  exact instanceOK s.level x b

theorem well (s : Source k) (x y : Nat) :
    (negated s.code x y).wf (context k) = true := by
  have w := instanceOK s.level y (room s 0 x)
  rw [WOEditor.instantiate] at w
  simp only [Fm.wf,Bool.and_eq_true] at w
  exact w.2.2

def start (s : Source k) (i x : Nat) (t : Pf) : Pf :=
  .ctrR (.exR .nat (firstBody s.code) (.num (numeral i))
    (.exR .nat (secondBody s.code i) (.num (numeral x)) t))

theorem opened (i x : Nat) {t : Pf}
    (h : infer (context k) t = some ⟨[packet],
      [.ex .nat (thirdBody s.code i x),WOEditor.output s.code]⟩) :
    infer (context k) (start s i x t) = some (goal s) := by
  have a : (Fm.ex .nat (firstBody s.code)).wf (context k) = true := (scope s.level s.code).2
  have b : (Fm.ex .nat (secondBody s.code i)).wf (context k) = true := instanceOK s.level i a
  have e : infer (context k) (.exR .nat (firstBody s.code) (.num (numeral i))
      (.exR .nat (secondBody s.code i) (.num (numeral x)) t)) =
      some ⟨[packet],[WOEditor.output s.code,WOEditor.output s.code]⟩ :=
    emit s.level _ i a (emit s.level _ x b h)
  rw [start,infer,e]
  simp only [↓reduceIte,goal]

def partialAt (s : Source k) (i x : Nat) : Pf :=
  start s i x (.wkR (.ex .nat (thirdBody s.code i x)) s.proof)

theorem begun (s : Source k) (i x : Nat) :
    infer (context k) (partialAt s i x) = some (goal s) := by
  apply opened
  simp only [infer,room s,s.checked,WOEditor.Cursor.goal,↓reduceIte]

def both (s : Source k) (i x y : Nat) (q : Pf) : Pf :=
  start s i x (.exR .nat (thirdBody s.code i x) (.num (numeral y))
    (.andR (.wkR (entry i x) s.proof) (.andR (.wkR (entry (i+1) y) s.proof) q)))

theorem complete (i x y : Nat) {q : Pf}
    (h : infer (context k) q = some ⟨[packet],[negated s.code x y,WOEditor.output s.code]⟩) :
    infer (context k) (both s i x y q) = some (goal s) := by
  apply opened
  apply emit s.level _ y (room s i x)
  rw [WOEditor.instantiate]
  simp only [infer,entryOK s.level,s.checked,WOEditor.Cursor.goal,↓reduceIte,h,
    decide_true,Bool.and_self]

def close (s : Source k) (q : Pf) :=
  Pf.unfocusR 1 (.wkR (WOEditor.output s.code) (.wkL packet q))

theorem closed {x y : Nat} {q : Pf}
    (h : infer (Ctx.empty k) q = some ⟨[],[negated s.code x y]⟩) :
    infer (context k) (close s q) = some ⟨[packet],[negated s.code x y,WOEditor.output s.code]⟩ := by
  have a : infer (context k) q = some ⟨[],[negated s.code x y]⟩ :=
    WOEditor.Room.grow (WOEditor.Room.empty .real) h
  simp only [close,infer,(scope s.level s.code).2,packetOK s.level,↓reduceIte,
    a,insertAt?,Option.map_some]

#print axioms begun
#print axioms complete
#print axioms closed
end StockSponsor.Live.Gentzen.Trial

set_option autoImplicit false
namespace StockSponsor.Live.Gentzen.Trial
open Z3Source StockInferVisitBound
open WOEditor (packet negated context)
open WOEditor.Direct (Source)
open Aperture.Graded (prefixOf)
open Aperture.Descent (Stream)
variable {k i x y n : Nat} {s : Source k} {p q : Pf} {o : Stream} {w : List Nat}

def layer (s : Source k) (i x y : Nat) (p : Pf) : Pf :=
  both s i x y (.wkR (negated s.code x y) p)

theorem wrap (i x y : Nat) (h : infer (context k) p = some (goal s)) :
    infer (context k) (layer s i x y p) = some (goal s) := by
  apply complete
  simp only [infer,well s,↓reduceIte,h,goal]

def back (s : Source k) : Nat → List Nat → Pf → Pf
  | _, [], p => p
  | y, x::w, p => back s x w (layer s w.length x y p)

theorem restored (x : Nat) (w : List Nat) (h : infer (context k) p = some (goal s)) :
    infer (context k) (back s x w p) = some (goal s) := by
  induction w generalizing p x with
  | nil => exact h
  | cons a w ih => exact ih a (wrap _ _ _ h)

def pending (s : Source k) : List Nat → Pf
  | [] => s.proof
  | x::w => back s x w (partialAt s w.length x)

def finish (s : Source k) (x y : Nat) (w : List Nat) (q : Pf) :=
  back s x w (both s w.length x y (close s q))

theorem accepted (s : Source k) (w : List Nat) :
    infer (context k) (pending s w) = some (goal s) := by
  cases w with
  | nil => exact s.checked
  | cons x w => exact restored x w (begun s _ x)

theorem installed (w : List Nat)
    (h : infer (Ctx.empty k) q = some ⟨[],[negated s.code x y]⟩) :
    infer (context k) (finish s x y w q) = some (goal s) :=
  restored x w (complete _ _ _ (closed h))

theorem linear (s : Source k) (x : Nat) (w : List Nat) (p q : Pf) :
    nodes (back s x w p) + nodes q = nodes (back s x w q) + nodes p := by
  induction w generalizing x p q with
  | nil => simp only [back,Nat.add_comm]
  | cons a w ih =>
    rw [back,back]
    have h := ih a (layer s w.length a x p) (layer s w.length a x q)
    generalize back s a w (layer s w.length a x p) = u at *
    generalize back s a w (layer s w.length a x q) = v at *
    simp only [layer,both,start,nodes] at h
    omega

theorem grows (s : Source k) (w : List Nat) (y : Nat) :
    nodes (pending s w) < nodes (pending s (y::w)) := by
  cases w with
  | nil => simp only [pending,back,partialAt,start,nodes]; omega
  | cons x w =>
    rw [pending,pending,back]
    let a := partialAt s w.length x
    let b := layer s w.length x y (partialAt s (x::w).length y)
    have h : nodes a < nodes b := by simp only [a,b,partialAt,start,layer,both,nodes]; omega
    exact Nat.lt_of_add_lt_add_right
      (show nodes (back s x w a) + nodes a < nodes (back s x w b) + nodes a by
        rw [← linear s x w a b]; exact Nat.add_lt_add_left h _)

def final (r : Receipt s) := finish s r.x r.y (r.tape.drop 2) r.ground

theorem sealed (r : Receipt s) :
    infer (context k) (final r) = some (goal s) := installed _ r.checked

theorem history {r : Receipt s} (a : r.From o w n q) :
    r.tape = o (n+1) :: o n :: (prefixOf n o).reverse := by
  rw [a.same,← List.reverse_reverse w,a.prefixEq,WOEditor.Machine.snoc (n+1),
    WOEditor.Machine.snoc n,List.reverse_append,List.reverse_append,
    List.reverse_singleton,List.reverse_singleton,List.singleton_append,List.singleton_append]

#print axioms accepted
#print axioms sealed
#print axioms grows
#print axioms history
end StockSponsor.Live.Gentzen.Trial

namespace StockSponsor.Live.Gentzen
open Z3Source
open WOEditor.Direct (Source)
open Aperture.Descent (Stream)
open StockIndexedSourceScopedRoute (lookupScope)
variable {k : Nat} {i : Input k} {s : Source k}
namespace Slot
variable (l : Slot i s)
def live (l : Slot i s) (w : List Nat) : Input k :=
  l.insert _ (Trial.accepted s w)

def doneAt (l : Slot i s) (r : Receipt s) : Input k :=
  l.insert _ (Trial.sealed r)

theorem starts : l.live [] = i := by
  apply Input.same
  change StockTheoryLeafEnvelope.Root.mk i.root.context
    (Replug.put i.root.context i.root.original l.site s.proof) = i.root
  rw [Replug.original l.located]


/-- Actual completed source proof for the selected direct slot, constructed
from the receipt emitted by the existing paid terminal trace. -/
def execute (l : Slot i s) (o : Stream) : Option (Input k) :=
  (Receipt.take s (Physical.Terminal.runTrace s o).terminal).map l.doneAt

theorem executed (l : Slot i s) (o : Stream) :
    ∃ r, Receipt.take s (Physical.Terminal.runTrace s o).terminal = some r ∧
      l.execute o = some (l.doneAt r) ∧
      (l.doneAt r).root.context = i.root.context ∧
      (l.doneAt r).sequent = i.sequent ∧
      (l.doneAt r).goal = i.goal ∧
      infer (l.doneAt r).root.context (l.doneAt r).root.original = some i.sequent ∧
      lookupScope (l.doneAt r).root l.site = some (l.scope,Trial.final r) := by
  obtain ⟨r,h,_⟩ := Receipt.fromRun s o
  refine ⟨r,h,?_,rfl,rfl,rfl,(l.doneAt r).ok,?_⟩
  · simp [execute,h]
  · exact l.inside (Trial.sealed r)

#print axioms doneAt
#print axioms starts
#print axioms executed
end Slot
end StockSponsor.Live.Gentzen
