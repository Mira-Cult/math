import OperationalCommon.WOQuestions.StockSponsorLiveWOQuestions


/-!
**Search terms** · encode arbitrary finite counter words into real questions |
every word ends waiting, every completed vector can return
the genuine delivery marker. No control depends on a reply.
-/
namespace StockSponsor.Live.WOEditor
open Z3Source Aperture
open Aperture.Bridge (PR test)


namespace Reserve
open Graph (GState GBox GOp follow follow_append)
open KB (Word before)
variable {g d n i j a h : Nat} {l : List GBox} {x y : GBox} {r w : Word}

def first (h : Nat) := [2*h+2] ++ expose 0 false
def letters : Nat → Word → Word
  | _,[] => []
  | i,j::w => j::(enter ++ expose (i+1) true ++ letters (i+1) w)

def code (h : Nat) (w : Word) := first h ++ letters 0 w

theorem concat {s t u : GState} (a : follow g d s w = some t)
    (b : follow g d t r = some u) : follow g d s (w ++ r) = some u :=
  (follow_append a r).trans b

theorem initial (g d h : Nat) :
    follow g (d+2) Graded.start (first h) = some
      (atQuestion d (2*h) [Graded.wrap (d+2) .dot] false) :=
  exposeAt g (2*h) .dot false (j := 0) (l := [Graded.wrap (d+2) .dot]) rfl

theorem later (g a p : Nat) (b : Bool) (e : Old d j l) :
    follow g (d+2) (atQuestion d (p+2) l b) (a::(enter ++ expose (j+1) true)) =
      some (atQuestion d p (value d a::l) true) :=
  concat (read g d (p+2) a l b) (exposeAt g p _ _ (e.next (value d a)))

theorem series (g : Nat) (e : Old d j l) (b : Bool) (size : w.length ≤ h) :
    ∃ l' b', Old d (j+w.length) l' ∧
      follow g (d+2) (atQuestion d (2*h) l b) (letters j w) =
        some (atQuestion d (2*(h-w.length)) l' b') := by
  induction w generalizing h j l b with
  | nil => exact ⟨l,b,e,rfl⟩
  | cons a w ih =>
    cases h with
    | zero => contradiction
    | succ h =>
      obtain ⟨l',b',v,z⟩ := ih (e.next (value d a)) true (h := h) (by simpa using size)
      rw [letters,List.length_cons,show j+(w.length+1)=j+1+w.length by omega,
        show h+1-(w.length+1)=h-w.length by omega,Nat.mul_succ]
      exact ⟨l',b',v,concat (later g a (2*h) b e) z⟩

theorem ask (g d : Nat) (size : w.length ≤ h) :
    ∃ l b, Old d w.length l ∧
      follow g (d+2) Graded.start (code h w) = some (atQuestion d (2*(h-w.length)) l b) := by
  obtain ⟨l,b,e,r⟩ := series g (d := d) (l := [Graded.wrap (d+2) .dot]) (j := 0)
    rfl false size
  rw [Nat.zero_add] at e
  exact ⟨l,b,e,concat (initial g d h) r⟩

theorem finish (g d a : Nat) (b : Bool) (e : Old d j l) :
    ∃ v, follow g (d+2) (atQuestion d 0 l b)
        ((a::enter) ++ [j+1,0,0,0,0,0]) = some (.run v []) ∧ Graded.Delivered (d+2) v := by
  let r := value d a::l
  have u : Old d (j+1) r := e.next (value d a)
  have s : j+1 < r.length := (List.getElem?_eq_some_iff.mp u).choose
  have step : Graded.step (Graded.clock g (d+2)) (value d a) (after d true)
      (j+1) (.build 0 r) = .run (Graded.wrap (d+2) .dot) (after d true) := by
    unfold Old at u
    simp only [Graded.step,Graded.clock,Nat.mod_eq_of_lt s,Graded.pick,u]
  rw [follow_append (read ..)]
  refine ⟨fold d (Graded.wrap (d+2) .dot),?_,rfl⟩
  change follow g (d+2) (.run (value d a) (.build 0 r :: after d true)) _ = _
  rw [follow,step]
  rfl

theorem success (g d a : Nat) (w : Word) :
    ∃ v, follow g (d+2) Graded.start
      (code w.length w ++ ((a::enter) ++ [w.length+1,0,0,0,0,0])) = some (.run v []) ∧
      Graded.Delivered (d+2) v := by
  obtain ⟨l,b,e,r⟩ := ask g d (Nat.le_refl w.length)
  rw [Nat.sub_self,Nat.mul_zero] at r
  rw [follow_append r]
  exact finish _ _ _ _ e

#print axioms ask
#print axioms success

end Reserve

end StockSponsor.Live.WOEditor
