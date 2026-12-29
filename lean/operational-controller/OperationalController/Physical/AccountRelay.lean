import OperationalController.Physical.AccountCore
set_option autoImplicit false
namespace StockSponsor.Live.Gentzen
open Aperture.Descent (Stream)
open WOEditor.Rounds (Same)
namespace Assignment
variable {k d : Nat} {A : Type} {m : Mark (k-2)}
  {p : Script (k-2) (Op k) A m} {o : Stream}

/-- Exactly the index information used by the account, independent of
    any representation of the query operand. -/
def IndexOrder : {m : Mark (k-2)} → Script (k-2) (Op k) A m → Nat → Prop
  | _,.stop _,_ => True
  | _,.tick _ _ t,n => IndexOrder (t ()) n
  | _,.ask d _ _ _ t,n => d = n ∧ ∀ r, IndexOrder (t r) (n+1)

theorem indexOrdered (a : ∀ z, Same d o z → consecutive d (replies (p.history z))) :
    IndexOrder p d := by
  induction p generalizing o d with
  | stop => trivial
  | tick e h t ih =>
    exact ih () (fun z v => a z v)
  | ask j e y h t ih =>
    have l : j = d := (a o (fun _ _ => rfl)).1
    subst j
    refine ⟨rfl,?_⟩
    intro r
    let u := WOEditor.Machine.replace o d r
    have c : Same d o u := (WOEditor.Machine.available o d r).1
    have b : u d = r := (WOEditor.Machine.available o d r).2
    apply ih
    intro z l
    have g : Same d o z := fun n v => (c n v).trans (l n (Nat.lt_succ_of_lt v))
    have f : z d = r := (l d (Nat.lt_succ_self _)).symm.trans b
    have x := a z g
    rw [Script.history,f] at x
    exact x.2

end Assignment
namespace Window
theorem pilotIndices {k : Nat} {i : Input k} (v : Window i) :
    Assignment.IndexOrder v.pilot 0 :=
  Assignment.indexOrdered (o:=fun _ => 0) (fun z _ => v.pilotFresh z)
end Window
end StockSponsor.Live.Gentzen
set_option autoImplicit false
namespace StockSponsor.Live.Gentzen.Bare
open RichGentzen Signed
open StockLogicalBase (embed embed_check)
open RichGentzen.Internal (CutTree)
open Printed (press cuts)
variable {k n m j x : Nat} {i : Input k} {t u : CutTree} {C D : Br}
open Shift (reserve)
open Online
variable {w : List Nat}
open Aperture.Descent (Stream)
open Aperture.Graded (prefixOf)
variable {a b : Mark (k-2)} {o : Stream} {A : Type} {d : Input k} {v : Window d}
  {r : Receipt v.job.1}
namespace Account
variable {g : Nat} {f : Strategy i} {q : Phase}
variable (f : Strategy i)

theorem relay {p : Script (k-2) (Op k) A a} (h : p.Every RoomFor)
    (e : Assignment.IndexOrder p w.length) (o : Stream) :
    Flow f none ((f.relay p h w (f.archive w)).history o) none := by
  induction p generalizing w with
  | stop => exact .nil _
  | tick _ _ _ ih =>
    rw [Strategy.relay,Script.history]
    refine Flow.prepend _ ?_ ?_ ?_
    · rfl
    · trivial
    · exact ih () h.2 e
  | @ask m j y b _ t ih =>
    let x := o j
    let s : Socket m x (b x) := (h x).1
    simp only [Strategy.relay,Script.history]
    refine Flow.prepend _ ?_ ?_ ?_
    · rfl
    · exact ⟨w,x,congrArg (fun r => some (r,x)) e.1,rfl,rfl,response s _ _⟩
    · rw [Strategy.serve]
      refine play f _ _ (response s) _ _ _ _ ?_
      exact ih (w:=x::w) x (h x).2 (e.2 x)

theorem ledger (v : Window d) (o : Stream) : Flow f none ((f.machine v).history o) none := by
  obtain ⟨_,_,a⟩ := v.execute o
  rw [(f.assembled a).1]
  exact (relay (w:=[]) f v.pilotRoom v.pilotIndices o).append (suffix ..)

theorem initial {l z : List (Record k)} (e : (f.machine v).history o = l++z) :
    charges l ≤ credits l ∧
    ∃ S, Flow f none l S ∧ Flow f S z none ∧
      credit S = credits l - charges l ∧ credit S + credits z = charges z := by
  have h := ledger f v o
  rw [e] at h
  obtain ⟨S,b,c,m,n⟩ := h.cut
  rw [credit,Nat.zero_add] at m n
  exact ⟨by omega,S,b,c,by omega,n⟩

#print axioms relay
#print axioms ledger
end Account
end StockSponsor.Live.Gentzen.Bare
