import OperationalCommon.WOJob.StockSponsorLiveWOJob


/-!
**Search terms** · prefix reservation for dependent sequencing | each call spends a
separate counter. The continuation receives only the actual returned value.
-/
namespace StockSponsor.Live.WOEditor
open Z3Source Aperture
open Aperture.Bridge (PR test)


namespace Reserve
open Graph (GState GBox GOp follow follow_append)
open KB (Word before)
variable {g d n i j a h : Nat} {l : List GBox} {x y : GBox} {r w : Word}

namespace Job
variable {A B : Type} {s : Job A} {z : A} {k : A → Job B} {y : B}
  {e : Event} {f : Unit → Job A}

def bind (n : Nat) (s : Job A) (k : A → Job B) : Job B :=
  match s with
  | .done x => k x
  | .due w e f => .due (n::w) e fun _ => bind n (f ()) k

def Small (n : Nat) : Job A → Prop
  | .done _ => True
  | .due [] _ _ => False
  | .due (i::_) _ _ => i < n

theorem Small.more (l : Small n s) : Small (n+1) s := by
  cases s with
  | done => trivial
  | due w =>
    cases w with
    | nil => contradiction
    | cons => exact Nat.lt_succ_of_lt l

theorem smaller (l : Small n s) (w : Word) : before (ticket s) (1::n::w) := by
  cases s with
  | done => rfl
  | due u =>
    cases u with
    | nil => contradiction
    | cons i =>
      have m : i < n := l
      simp [ticket,before,m]

theorem smallBind (l : Small n (k z)) (a : Paid h s z) :
    Small (n+1) (bind n s k) := by
  cases a with
  | done => exact l.more
  | due => exact Nat.lt_succ_self n

theorem bindLess (a : Paid h s z) (l : Small n (k z)) (b : before (ticket s) (1::w)) :
    before (ticket (bind n s k)) (1::n::w) := by
  cases a with
  | done => exact smaller l w
  | due => simpa [ticket,before,bind] using b

theorem Paid.bind (a : Paid h s z) (l : Small n (k z)) (b : Paid (h+1) (k z) y) :
    Paid (h+1) (bind n s k) y := by
  induction a with
  | done => exact b
  | due r e v ih => exact .due (Nat.succ_le_succ r) (bindLess v l e) (ih l b)

#print axioms Paid.bind

end Job

end Reserve

end StockSponsor.Live.WOEditor
