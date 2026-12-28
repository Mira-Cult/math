import ModeArithmeticQuote

/-! Search terms · submitted proof output interface | witness can be late | first failure | prefix of unchanged input | private digits and terminal signal -/
set_option autoImplicit false
namespace Subclock.FiniteType.Extract
open Aperture Aperture.Tier Aperture.Tier.Native Aperture.Tier.Native.Ask
open Aperture.Pure.Oracle (E Run Data Env initial)
open Aperture.Pure (extend)
open Aperture.Descent (Stream)
open Negative.Terms (Scene Box)
variable {i j k n d l : Nat}
variable {U V W : Stage} {c : Limit} {A B D : Type}

open Aperture.Bridge (PR test)
open Aperture.Graded Aperture.Graded.Port
open Aperture.Pure.Online (library)
variable {p : PR 2}

/-- Internal result of interpreting a proof. The side condition
is derived by the interpreter. It need not say "first". -/
structure Witness (c : Limit) (p : PR 2) where
  value : Stream → Nat
  program : Map c value
  failed : ∀ g : Stream, test p (g (value g+1)) (g (value g)) ≠ 1

structure Reader (c : Limit) (p : PR 2) where
  source : Ask.Source 0
  good : Good c source.typed
  correct : Correct (test p) source

def Witness.read (w : Witness c p) : Reader c p := by
  obtain ⟨a,h,e⟩ := produce w.program
  refine ⟨a,h,fun g n r => ?_⟩
  obtain rfl : n = w.value g := Data.num.inj (r.unique (e g))
  exact w.failed g

namespace Reader
variable (r : Reader c p)

def height := expense r.source.typed

theorem least (k : Nat) : within k r.source.typed ↔ r.height ≤ k :=
  criterion _ r.good.least

theorem bound (s : Reader (some l) p) : s.height ≤ l := s.good.2 l rfl

def install : Service.Printed 0 p r.source :=
  build r.height r.source p r.good.least

theorem exact (h : r.install.guard ≤ d) :
    Service.PaidBy 0 p r.source (Nat.le_trans r.install.covers h) (r.install.token h) :=
  exactFirst r.install h r.correct

theorem literal (h : r.install.guard ≤ d) (g : Stream) :
    ∃ (i : Nat) (u : List Nat) (xs : List Event) (z : Cell),
      Failure.Bad (test p) g i ∧
      (r.install.token h).Chosen 0 Graded.start (u ++ [i]) ∧
      Receipt 0 d 0 Graded.start (u ++ [i]) xs z ∧
      Delivered d (forget.box z) ∧ xs.flatMap Event.answers = prefixOf (i+2) g ∧
      ∀ t, Descent.reads (outcome (library p) r.source (Nat.le_trans r.install.covers h) true)
        (appendTo (u ++ [i]) t) = u.length+1 := by
  obtain ⟨i,_,xs,z,b,_,a,v,_,m,t,⟨u,rfl⟩,e⟩ := (r.exact h).2.2.2 g
  exact ⟨i,u,xs,z,b,a,v,m,t,fun f =>
    (e f).trans (by rw [List.length_append]; rfl)⟩

end Reader

#print axioms Witness.read
#print axioms Reader.bound
#print axioms Reader.install
#print axioms Reader.literal

end Subclock.FiniteType.Extract
