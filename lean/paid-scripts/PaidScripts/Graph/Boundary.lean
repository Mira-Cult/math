import PaidScripts.Graph.History

/-!
**Search terms** · suspended graph continuation | physical ask | read response |
query at any event position | strict cofinal sequence of siblings

A port remembers the literal call target and the outside stack. Its answer
rule is forced by the machine. Every trace containing a reply gives a port.
-/

set_option autoImplicit false
set_option warningAsError true

namespace StockSponsor.Graph

open Aperture hiding State Box Op clock step start wrap clockLabel Trace
open Aperture.KB (Word pack unpack before valid earlier)
open Aperture.Graded (State Box Op clock step start wrap clockLabel Trace capOmega)
open Aperture.Graded.Wide (literalOrder)

variable {g d : Nat} {h : Word}


/-- A query appointment on the physical machine. The stack is outside the
responding call and survives for every possible reply. -/
structure Port (g d : Nat) (h : Word) where
  x : GBox
  f : GBox
  stack : List GOp
  hit : follow g d start h = some (.run x (.ask f :: stack))

namespace Port

def waiting (p : Port g d h) : GState := .run p.x (.ask p.f :: p.stack)

def resume (p : Port g d h) (a : Nat) : GState :=
  .run (wrap d (.num a true)) (.call (wrap d p.f) :: .observe :: p.stack)

theorem advance (p : Port g d h) (a : Nat) :
    follow g d start (h ++ [a]) = some (p.resume a) := by
  rw [follow_append p.hit]
  rfl

theorem reply (p : Port g d h) (a : Nat) :
    Trace (clock g d) clockLabel p.waiting [.reply a] (p.resume a) :=
  .cons (a := a) (.nil _)

theorem unique (p q : Port g d h) : p = q := by
  cases p with
  | mk x f k e =>
    cases q with
    | mk y b l j =>
      have t := e.symm.trans j
      cases t
      rfl

theorem smaller (p : Port g d h) (n : Nat) :
    literalOrder.lt (index g d (h ++ [n])) (index g d h) := snoc_lt p.hit (p.advance n)

theorem increasing (p : Port g d h) (n m : Nat) :
    literalOrder.lt (index g d (h ++ [n])) (index g d (h ++ [m])) ↔ n < m := by
  rw [lt_iff (live (p.advance n)) (live (p.advance m)),index_word,index_word]
  exact snoc_cmp (g :: d :: h) n m

theorem cofinal (p : Port g d h) {y} (lo : literalOrder.lt y (index g d h)) :
    literalOrder.lt y (index g d (h ++ [y+1])) :=
  jump lo (Nat.lt_succ_self _) [] (live (p.advance _))

end Port

/-- Split a real trace without erasing controls. The prefix may itself
already contain arbitrarily many queries. -/
theorem expose {s t : GState} {es vs : List Event} {n}
    (run : Trace (clock g d) clockLabel s (es ++ .reply n :: vs) t)
    (atS : follow g d start h = some s) :
    ∃ (w : Word) (p : Port g d (h ++ w)), w.length = es.length ∧
      follow g d s w = some p.waiting ∧ Trace (clock g d) clockLabel s es p.waiting ∧
      Trace (clock g d) clockLabel (p.resume n) vs t := by
  induction es generalizing h s with
  | nil =>
    simp only [List.nil_append] at run
    generalize eq : Event.reply n :: vs = events at run
    cases run with
    | nil => contradiction
    | @cons x k op a tail t rest =>
      cases op <;> simp [clockLabel] at eq
      obtain ⟨rfl,rfl⟩ := eq
      exact ⟨[],⟨x,_,k,by rw [List.append_nil]; exact atS⟩,rfl,rfl,.nil _,rest⟩
  | cons u es ih =>
    cases run with
    | @cons x k op a tail t rest =>
      have later : follow g d start (h ++ [a]) = some (step (clock g d) x k a op) := by
        rw [follow_append atS]; rfl
      obtain ⟨w,p,l,r,e,f⟩ := ih rest later
      revert p
      rw [List.append_assoc]
      intro p r e f
      exact ⟨a :: w,p,congrArg Nat.succ l,r,.cons e,f⟩

/-- Non-vacuity at every grade and every positive guard depth. The clock
builds the application of the launch atom to a closure, then observes. -/
def gateWord : Word := [2,2,0,0,1,0,0,0,0,0,0]

def gate (g d : Nat) : Port g (d+1) gateWord :=
  let f := Box.guard d (.shift 0) true
    (.guard d (.shift 0) true (wrap (d+1) (.clos 0 [wrap (d+1) .dot])))
  let x := Box.guard d (.shift 0) false
    (.guard d (.shift 0) false (wrap (d+1) (.tag 0 0 (.gate f))))
  ⟨x,f,[],rfl⟩

#print axioms Port.cofinal
#print axioms Port.increasing
#print axioms expose
#print axioms gate

end StockSponsor.Graph
