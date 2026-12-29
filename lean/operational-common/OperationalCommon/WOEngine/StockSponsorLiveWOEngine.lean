import OperationalCommon.WORec.StockSponsorLiveWORecPin


/-!
**Search terms** · total original Pf generation at all primitive-recursive
programs and all inputs | structural calls return the numeral and
the proof together. No choice of a proof, search or supplied trace.
-/
namespace StockSponsor.Live.WOEditor
open Z3Source Aperture
open Aperture.Bridge (PR test)


namespace Tile

open Names (numeral quoteVec fill slot assign tag)
open Formula (represent terms Terms TermOK)
open Bridge (cons)
variable {c : Ctx} {Γ Δ : List Fm} {A B C : Fm} {s : SortTy}
  {n m r i j k : Nat} {x y z : NumTm}

variable {a : Nat → Nat} {l : Nat} {t : NumTm}

variable {b : PR m} {f : PR (m+2)} {xs : Fin m → Nat}

structure Answer (p : PR m) (xs : Fin m → Nat) where
  value : Nat
  bound : Pin p xs value
  correct : value = p.eval xs

abbrev sequence (b : PR m) (f : PR (m+2)) (xs : Fin m → Nat) (i : Nat) :=
  (PR.recN b f).eval (cons i xs)

theorem sequenceZero (b : PR m) (f : PR (m+2)) (xs : Fin m → Nat) :
    sequence b f xs 0 = b.eval xs := rfl

theorem sequenceNext (b : PR m) (f : PR (m+2)) (xs : Fin m → Nat) (i : Nat) :
    sequence b f xs (i+1) = f.eval (args xs i (sequence b f xs i)) := rfl

structure Tape (b : PR m) (f : PR (m+2)) (xs : Fin m → Nat) (l : Nat) where
  values : Nat → Nat
  base : Pin b xs (values 0)
  rows : StepRows f xs values l
  last : values l = sequence b f xs l

def first (f : PR (m+2)) (h : Answer b xs) : Tape b f xs 0 :=
  ⟨fun _ => h.value,h.bound,fun _ e => (Nat.not_lt_zero _ e).elim,h.correct.trans
    (sequenceZero b f xs).symm⟩

def snoc (t : Tape b f xs l) (h : Answer f (args xs l (t.values l))) :
    Tape b f xs (l+1) := by
  let u (i : Nat) := if i = l+1 then h.value else t.values i
  have old (i : Nat) (v : i ≤ l) : u i = t.values i := ite_eq_right (by omega)
  have new : u (l+1) = h.value := ite_eq_left rfl
  refine ⟨u,by rw [old _ (by omega)]; exact t.base,?_,?_⟩
  · intro i e
    rw [old i (by omega)]
    by_cases z : i = l
    · subst i
      rw [new]
      exact h.bound
    · rw [old _ (by omega)]
      exact t.rows i (by omega)
  · rw [new,h.correct,sequenceNext,t.last]

def runRows (a : Answer b xs) (step : ∀ ys, Answer f ys) : (l : Nat) → Tape b f xs l
  | 0 => first f a
  | l+1 =>
    let t := runRows a step l
    snoc t (step (args xs l (t.values l)))

def recurse (b : PR m) (f : PR (m+2)) (a : ∀ xs, Answer b xs)
    (step : ∀ ys, Answer f ys) (zs : Fin (m+1) → Nat) : Answer (.recN b f) zs := by
  let xs := fun i : Fin m => zs i.succ
  let t := runRows (a xs) step (zs 0)
  have e : cons (zs 0) xs = zs := by funext i; cases i using Fin.cases <;> rfl
  exact ⟨t.values (zs 0),cast (congrArg (fun w => Pin (.recN b f) w (t.values (zs 0))) e) (recPin t.base t.rows),
    t.last.trans (congrArg (PR.eval (.recN b f)) e)⟩

def combine {p : PR n} {q : Fin n → PR m} (u : ∀ i, Answer (q i) xs)
    (v : ∀ ys, Answer p ys) : Answer (.comp p q) xs :=
  let y := fun i => (u i).value
  let a := v y
  ⟨a.value,compose (ys := y) (fun i => (u i).bound) a.bound,
    a.correct.trans (congrArg (PR.eval p) (funext fun i => (u i).correct))⟩

def engine : {n : Nat} → (p : PR n) → (xs : Fin n → Nat) → Answer p xs
  | _,.zero,xs => ⟨0,zero xs,rfl⟩
  | _,.succ,xs => ⟨xs 0+1,succ xs,rfl⟩
  | _,.proj i,xs => ⟨xs i,proj xs i,rfl⟩
  | _,.comp p q,xs => combine (fun i => engine (q i) xs) (engine p)
  | _,.recN b f,xs => recurse b f (engine b) (engine f) xs

#print axioms sequenceNext
#print axioms snoc
#print axioms engine

end Tile

end StockSponsor.Live.WOEditor
