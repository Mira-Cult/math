import OperationalCommon.WOLimit.StockSponsorLiveWOLimit


/-!
**Search terms** · guarded numeral read, physical single-sample driver, reverse
reply log, exact displayed proof without rereading the stream. A private
instruction has no input request even under eager evaluation.
-/
namespace StockSponsor.Live.WOEditor
open Z3Source Aperture
open Aperture.Bridge (PR test)

open Tier.Source
open Aperture.Graded
open Aperture.Graded.Realize (Shows)
open Aperture.KB (Word)
open StockSponsor.Graph (follow Legal)
open StockSponsor.Graph.Numeric (yes)
open Aperture.Graded.Wide (literal literalOrder)

namespace Machine

variable {k g d K : Nat} {i : Target.Input k} {b : Graded.Raw.Body g d}

variable {x y : Frame g d} {o : Descent.Stream} {t u : Tree Nat}

structure Log (g d : Nat) where
  core : Frame g d
  saved : List Nat

def site (x : Frame g d) : Option Nat :=
  match x.raw with
  | .run _ (.ask _::_) => some x.cursor.index
  | _ => none

/-- Suspending the continuation makes the observable IO boundary
explicit. An advance or a stop does not receive an oracle. -/
inductive Request (g d : Nat) where
  | idle (result : Option (Log g d))
  | ask (j : Nat) (resume : Nat → Option (Log g d))

def request (b : Graded.Raw.Body g d) (z : Log g d) : Request g d :=
  match site z.core with
  | none => .idle ((tick b z.core 0).map fun v => ⟨v,z.saved⟩)
  | some j => .ask j (fun n => (tick b z.core n).map fun v => ⟨v,n::z.saved⟩)

def reply (o : Descent.Stream) : Request g d → Option (Log g d)
  | .idle r => r
  | .ask j cont => cont (o j)

def log (o : Descent.Stream) (x : Frame g d) : Log g d := ⟨x,(record o x).reverse⟩

def render (i : Target.Input k) (z : Log g d) : Mixed :=
  match answer z.core with
  | none => Mixed.openAt i .start z.saved.reverse
  | some (n,a,y) => Mixed.plug i .start z.saved.reverse (.witness n a y)

theorem displayed : render i (log o x) = display i o x := by
  simp only [render,display,pending,log,List.reverse_reverse]
  cases answer x <;> rfl

theorem advance (b : Graded.Raw.Body g d) (o : Descent.Stream) (x : Frame g d) :
    reply o (request b (log o x)) = (frame b x o).map (log o) := by
  rcases x with ⟨s,c,w⟩
  cases s with
  | blocked => rfl
  | run v l =>
    cases l with
    | nil => rfl
    | cons op l =>
      cases p : Graded.Raw.visible op with
      | false =>
        have z : site (g := g) (d := d) ⟨.run v (op::l),c,w⟩ = none := by
          cases op <;> first | rfl | contradiction
        simp only [reply,request,log,z,frame,tick,p,Bool.false_eq_true,↓reduceIte,
          Option.map_some,record]
      | true =>
        have z : site (g := g) (d := d) ⟨.run v (op::l),c,w⟩ = some c.index := by
          cases op <;> first | rfl | contradiction
        simp only [reply,request,log,z,frame,tick,p,↓reduceIte,Option.map_some,record,
          Cursor.position,snoc,List.reverse_append,List.reverse_singleton,List.singleton_append]

def online (b : Graded.Raw.Body g d) (o : Descent.Stream) : Nat → Option (Log g d)
  | 0 => some ⟨initial g d,[]⟩
  | m+1 => (online b o m).bind fun z => reply o (request b z)

theorem onlineExact (b : Graded.Raw.Body g d) (o : Descent.Stream) (m : Nat) :
    online b o m = (walk b o m).map (log o) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [online,ih,walk]
    cases walk b o m with
    | none => rfl
    | some x => exact advance b o x

theorem availableAt {m : Nat} {z : Log (grade i) (width i)}
    (e : online (body i) o m = some z) :
    run i o m = some z.core ∧ z.saved.reverse = record o z.core ∧
    render i z = display i o z.core := by
  rw [onlineExact] at e
  cases a : walk (body i) o m with
  | none => rw [a] at e; contradiction
  | some x =>
    rw [a,Option.map_some] at e
    cases e
    exact ⟨a,List.reverse_reverse _,displayed⟩

end Machine

end StockSponsor.Live.WOEditor
