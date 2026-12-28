import GradedClocks.Internal.ApertureOnline
import GradedClocks.Internal.AperturePrimitive

namespace Aperture.Pure.Online
open Syntax (Proper)
open Bridge

def zero : S := .lam (.lam (.var 0))
def succ : S := .lam (.lam (.lam (.app (.var 1) (.app (.app (.var 2) (.var 1)) (.var 0)))))

def zeroTyped (Γ : List Proper) : CBV Γ zero N := .gen trivial (.lam (.lam (.var rfl)))

def atType {Γ m} (a : Proper) (d : CBV Γ m N) :
    CBV Γ m (Syntax.normalize (.proper a)
      (.arr (.arr (.var 0) (.var 0)) (.arr (.var 0) (.var 0)))) :=
  .spec (.proper a) d

def succTyped (Γ : List Proper) : CBV Γ succ (.arr N N) :=
  .lam (.gen trivial (.lam (.lam (.app (a := .var 0) (.var rfl)
    (.app (a := .var 0) (.app (a := .arr (.var 0) (.var 0))
      (atType (.var 0) (.var rfl)) (.var rfl)) (.var rfl))))))

theorem zeroOK (ρ : Locals) : Yields zero ρ (Num 0) := by
  apply lam
  intro P f _ k t h
  apply Runs.beta
  apply Runs.lam
  apply h
  intro x hx l u finish
  exact .beta (.var (finish x hx))

theorem succOK (ρ : Locals) : Yields succ ρ (fun f => ∀ i, Arrow (Num i) (Num (i+1)) f) := by
  apply lam
  intro i n hn k t h
  apply Runs.beta
  apply Runs.lam
  apply h
  intro P f step l u post
  apply Runs.beta
  apply Runs.lam
  apply post
  intro x hx z w finish
  apply Runs.beta
  apply Runs.app
  apply Runs.var
  apply Runs.arg
  apply Runs.app
  apply Runs.app
  apply Runs.var
  apply Runs.arg
  apply Runs.var
  apply Runs.fn
  apply hn P f step
  intro g hg
  apply Runs.arg
  apply Runs.var
  apply Runs.fn
  apply hg x hx
  intro y hy
  exact .fn (step i y hy _ _ finish)

-- Only numerical projections are used, so the pair can be monomorphic.
def Select := Proper.arr N (.arr N N)
def Pair := Proper.arr Select N
def mk : S := .lam (.lam (.lam (.app (.app (.var 0) (.var 2)) (.var 1))))
def get (snd : Bool) : S := .lam (.lam (.var (if snd then 0 else 1)))
def Both (a b : Nat) (v : Value) :=
  ∀ (P : Pred) f, Arrow (Num a) (Arrow (Num b) P) f → Calls v f P

def mkTyped (Γ : List Proper) : CBV Γ mk (.arr N (.arr N Pair)) :=
  .lam (.lam (.lam (.app (a := N) (.app (a := N) (.var rfl) (.var rfl)) (.var rfl))))

def getTyped (Γ : List Proper) (s : Bool) : CBV Γ (get s) Select := by
  cases s <;> exact .lam (.lam (.var rfl))

theorem mkOK (ρ : Locals) (a b : Nat) :
    Yields mk ρ (Arrow (Num a) (Arrow (Num b) (Both a b))) := by
  apply lam
  intro x hx k t h
  apply Runs.beta
  apply Runs.lam
  apply h
  intro y hy l u post
  apply Runs.beta
  apply Runs.lam
  apply post
  intro P f hf z w finish
  apply Runs.beta
  apply Runs.app
  apply Runs.app
  apply Runs.var
  apply Runs.arg
  apply Runs.var
  apply Runs.fn
  apply hf x hx
  intro g hg
  exact .arg (.var (.fn (hg y hy _ _ finish)))

theorem getOK {ρ : Locals} {a b m} (s : Bool) (h : Yields m ρ (Both a b)) :
    Yields (.app m (get s)) ρ (Num (if s then b else a)) := by
  intro k t post
  apply Runs.app
  apply h
  intro v hv
  apply Runs.arg
  apply Runs.lam
  apply Runs.fn
  refine hv _ _ ?_ k t post
  intro x hx l u cont
  apply Runs.beta
  apply Runs.lam
  apply cont
  intro y hy z w finish
  cases s
  · exact .beta (.var (finish x hx))
  · exact .beta (.var (finish y hy))

end Aperture.Pure.Online
