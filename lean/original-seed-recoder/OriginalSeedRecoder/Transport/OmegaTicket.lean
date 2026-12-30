import OriginalSeedRecoder.Transport.OmegaRead
import OriginalSeedRecoder.Transport.ZeroFold
namespace Aperture.PRA.Finite.Expr
open Bridge Code
open Exec (flip gapAt linkAt liftAt pin eqv eqvHit eqvMiss less)
open BoolCode
variable {M : Type} [Ops M] [Model M]

/-! A printed ticket stores the remaining public stencil width in its
first coordinate. The binary recursor uses that coordinate, not a
meta-level bound or the size of a caller's changing parameters. -/

def blankTicket (b : M) := pairN b (pairN Z Z)
def hitTicket (b c : M) := pairN b (pairN O c)
def arrTicket (b u v : M) := pairN b (pairN (lit 2) (pairN u v))
def boxTicket (b u : M) := pairN b (pairN (lit 3) u)
def wt (w : M) := F (G w)
def wd (w : M) := G (G w)
def wleft (w : M) := eqv (wt w) (lit 2) (F (wd w)) (wd w)
def wright (w : M) := G (wd w)
def cap (w u : M) := pairN (P (F w)) (G u)
def wl (w : M) := cap w (wleft w)
def wr (w : M) := cap w (wright w)

theorem capEq {w u : M} (b : F u = P (F w)) : cap w u = u := by
  rw [cap,← b,pair_decode]

theorem wlHt (w : M) : F (wl w) = P (F w) := fstPair ..
theorem wrHt (w : M) : F (wr w) = P (F w) := fstPair ..

theorem wlArr {b u : M} (v : M) (k : F u = P b) : wl (arrTicket b u v) = u := by
  unfold wl wleft wt wd arrTicket
  rw [sndPair,fstPair,sndPair,eqvHit _ _ rfl,fstPair]
  exact capEq (by rw [fstPair,k])

theorem wrArr {b v : M} (u : M) (k : F v = P b) : wr (arrTicket b u v) = v := by
  unfold wr wright wd arrTicket
  rw [sndPair,sndPair,sndPair]
  exact capEq (by rw [fstPair,k])

theorem wlBox {b u : M} (k : F u = P b) : wl (boxTicket b u) = u := by
  unfold wl wleft wt wd boxTicket
  rw [sndPair,fstPair,sndPair,Exec.eqvLit,ite_eq_right (show (3:Nat) ≠ 2 by decide)]
  exact capEq (by rw [fstPair,k])

structure TicketFold where
  childL : PR 1
  childR : PR 1
  decideN : PR 1

namespace TicketFold
variable (s : TicketFold)

def recur : Fold where
  base := at1 s.decideN (pairN sym (pairN Z Z))
  left := pairN (wl (F sym)) (at1 s.childL sym)
  right := pairN (wr (F sym)) (at1 s.childR sym)
  combine := s.decideN
  rank := F (F sym)

theorem weight (u : M) : s.recur.weight u = F (F u) := by
  simp only [Fold.weight,recur,omega_quote]

theorem leftE (u : M) : at1 s.recur.left u = pairN (wl (F u)) (at1 s.childL u) := by
  simp only [recur,wl,wleft,cap,wt,wd,omega_quote]
theorem rightE (u : M) : at1 s.recur.right u = pairN (wr (F u)) (at1 s.childR u) := by
  simp only [recur,wr,wright,cap,wd,omega_quote]

theorem good : s.recur.Good M := by
  intro u h
  simp only [weight] at h
  simp only [weight,leftE,rightE,fstPair,wlHt,wrHt]
  have e : P (F (F u)) <ₚ F (F u) := by unfold LTh;rw [pos h];exact leR _
  exact ⟨e,e⟩

def call (w e : M) := at1 s.recur.term (pairN w e)
def finish (w e l r : M) := at1 s.decideN (pairN (pairN w e) (pairN l r))

theorem leaf {w : M} (e : M) (h : F w = Z) : s.call w e = s.finish w e Z Z := by
  rw [call,Fold.leaf _ (by rw [weight,fstPair,h])]
  simp only [finish,recur,omega_quote]

theorem fork {w : M} (e : M) (h : F w ≠ Z) : s.call w e =
    s.finish w e (s.call (wl w) (at1 s.childL (pairN w e)))
      (s.call (wr w) (at1 s.childR (pairN w e))) := by
  rw [call,Fold.node _ s.good (by rw [weight,fstPair];exact h),leftE,rightE,fstPair]
  rfl

theorem eitherCase (w e : M) :
    (F w = Z ∧ s.call w e = s.finish w e Z Z) ∨
    (F w ≠ Z ∧ s.call w e =
      s.finish w e (s.call (wl w) (at1 s.childL (pairN w e)))
        (s.call (wr w) (at1 s.childR (pairN w e)))) := by
  by_cases k : F w = Z
  · exact .inl ⟨k,s.leaf _ k⟩
  · exact .inr ⟨k,s.fork _ k⟩

end TicketFold

#print axioms TicketFold.good
#print axioms TicketFold.eitherCase
end Aperture.PRA.Finite.Expr
