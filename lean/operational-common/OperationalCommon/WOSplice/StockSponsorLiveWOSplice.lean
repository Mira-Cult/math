import OperationalCommon.WOEdits.StockSponsorLiveWOEdits


/-!
**Search terms** · mixed proof term, the entire countably branching replacement
of the suspended Stock occurrence, exact reselection by the reply.
The existential and the numeral premise have different conclusions.
-/
namespace StockSponsor.Live.WOEditor
open Z3Source Aperture
open Aperture.Bridge (PR test)

open Tier.Source
variable {k : Nat} {i : Target.Input k} {c : Cursor} {t u : Tree Nat}

/-- A checked finite piece, a terminal arithmetic macro, the Stock
one-hole context request, or the new numeral rule. -/
inductive Mixed where
  | stock (q : Pf)
  | witness (n x y : Nat)
  | spine (c : Cursor) (q : Mixed)
  | omegaL (c : Cursor) (child : Nat → Mixed)

namespace Mixed

def expand (i : Target.Input k) (c : Cursor) : Tree Nat → Mixed
  | .leaf =>
    match c with
    | .edge n x y => .witness n x y
    | _ => .stock (c.pending i)
  | .node f => .spine c (.omegaL c (fun j => expand i (c.read j) (f j)))

/-- Forget the macro where it is finitary. Neither infinitary branching
nor a call to the ground admissibility theorem computes a Stock proof. -/
def finite : Mixed → Option Pf
  | .stock q => some q
  | .spine c a => (finite a).map c.request
  | _ => none

/-- All sequents here are in the opened real context. The premises of
a spine are typed at the port. The omega rule alone changes the hole
into the entire family of numeral premises. -/
inductive Typed (i : Target.Input k) : Mixed → Z3Source.Seq → Prop where
  | stock {q s} : infer (context k) q = some s → Typed i (.stock q) s
  | witness {n x y} : Closing i n x y → Typed i (.witness n x y) (Cursor.goal i.code (.edge n x y))
  | spine {a : Cursor} {q} : Cursor.Issue i a → Typed i q (a.hole i.code) →
      Typed i (.spine a q) (a.goal i.code)
  | omegaL {a : Cursor} {f} : Cursor.Issue i a →
      (∀ j, Typed i (f j) ((a.read j).goal i.code)) →
      Typed i (.omegaL a f) (a.hole i.code)

def pending (i : Target.Input k) (c : Cursor) := stock (c.pending i)

def waiting (i : Target.Input k) (c : Cursor) := spine c (.stock (c.suspend i))

def family (i : Target.Input k) (c : Cursor) := omegaL c (fun j => pending i (c.read j))

def renew (i : Target.Input k) (c : Cursor) := spine c (family i c)

/-- Each individual Stock move still has the original proof inside
its child. The replacement itself is a whole family at exactly the
same sequent as the exposed subderivation. -/
theorem splice (a : Cursor.Issue i c) :
    finite (waiting i c) = some (c.expose i) ∧
    owned (context k) (c.expose i) c.holePath (c.suspend i) ∧
    Typed i (stock (c.suspend i)) (c.hole i.code) ∧
    Typed i (family i c) (c.hole i.code) ∧
    Typed i (waiting i c) (c.goal i.code) ∧
    Typed i (renew i c) (c.goal i.code) := by
  have b : Typed i (family i c) (c.hole i.code) := by
    apply Typed.omegaL a
    intro j
    apply Typed.stock
    rw [Cursor.reply]
    simpa only [Cursor.instantiateAt,Cursor.side] using (a.resume j).1
  exact ⟨rfl,a.portHere,.stock a.wait,b,.spine a (.stock a.wait),.spine a b⟩

/-- A completed unfolding contains no stock suspension. -/
inductive Finished : Mixed → Prop where
  | witness (n x y) : Finished (.witness n x y)
  | branch {a : Cursor} {f} : (∀ j, Finished (f j)) → Finished (.spine a (.omegaL a f))

theorem result (a : Edits i c t) :
    Typed i (expand i c t) (c.goal i.code) ∧ Finished (expand i c t) := by
  induction a with
  | retire h => exact ⟨.witness h,.witness _ _ _⟩
  | renew h _ ih => exact ⟨.spine h (.omegaL h (fun j => (ih j).1)),.branch (fun j => (ih j).2)⟩

/-- The selected normal form is forced by the test, even when there
are different proofs and different ground expansions. -/
theorem unique {j : Target.Input k} (a : Edits i c t) (b : Edits j c u)
    (eq : ∀ y x, test i.code y x = 1 ↔ test j.code y x = 1) : t = u := by
  induction a generalizing u with
  | @retire n x y h =>
    cases b with
    | retire => rfl
    | renew r _ => exact (h.bad ((eq _ _).mpr r.productive)).elim
  | renew h _ ih =>
    cases b with
    | retire r => exact (r.bad ((eq _ _).mp h.productive)).elim
    | renew _ b => exact congrArg Tree.node (funext fun n => ih n (b n))

end Mixed

end StockSponsor.Live.WOEditor
