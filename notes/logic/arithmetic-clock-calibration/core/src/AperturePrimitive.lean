namespace Aperture.Bridge

inductive PR : Nat → Type where
  | zero {n} : PR n
  | succ : PR 1
  | proj {n} (i : Fin n) : PR n
  | comp {n m} (f : PR m) (args : Fin m → PR n) : PR n
  | recN {n} (base : PR n) (step : PR (n+2)) : PR (n+1)

def cons {n} (x : Nat) (xs : Fin n → Nat) : Fin (n+1) → Nat := Fin.cases x xs

def PR.eval {n} : PR n → (Fin n → Nat) → Nat
  | .zero, _ => 0
  | .succ, xs => xs 0 + 1
  | .proj i, xs => xs i
  | .comp f args, xs => f.eval (fun i => (args i).eval xs)
  | .recN base next, xs =>
    let rest := fun i => xs i.succ
    Nat.rec (base.eval rest) (fun i r => next.eval (cons r (cons i rest))) (xs 0)

def test (e : PR 2) (y x : Nat) := e.eval (cons y (cons x Fin.elim0))

end Aperture.Bridge
