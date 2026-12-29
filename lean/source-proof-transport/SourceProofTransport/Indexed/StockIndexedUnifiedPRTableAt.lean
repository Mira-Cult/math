import SourceProofTransport.Indexed.StockIndexedUnifiedPRTable

set_option warningAsError true
set_option autoImplicit false

namespace StockIndexedUnifiedPRTableAt
open Aperture.Bridge Aperture.Code Aperture.Batch
open StockIndexedUnifiedPRPaint (pushPR runPush)
open StockIndexedUnifiedPRArithmetic (inspectWord)
open StockIndexedUnifiedPRTable (OnTable pickHead pickTail)

def three {n : Nat} (f : PR 3) (a b c : PR n) : PR n :=
  .comp f (Fin.cases a (Fin.cases b (fun _ => c)))

def run3 (f : PR 3) (a b c : Nat) : Nat := f.eval (cons a (cons b (cons c Fin.elim0)))

theorem runThree {n : Nat} (f : PR 3) (a b c : PR n) (args : Fin n → Nat) :
    (three f a b c).eval args = run3 f (a.eval args) (b.eval args) (c.eval args) := by
  unfold three run3
  rw [PR.eval]
  congr 1
  funext i
  refine Fin.cases rfl ?_ i
  intro j
  refine Fin.cases rfl ?_ j
  intro p
  exact Fin.cases rfl (fun x => Fin.elim0 x) p

def pushAt (f : PR 3) : PR 3 :=
  pushPR (three f (.proj 1) (.proj 0) (.proj 2)) (.proj 0)

def tableAt (f : PR 3) : PR 2 := .recN .zero (pushAt f)

def appendAt (f : PR 3) : PR 2 := three f (.proj 0) (two (tableAt f) (.proj 0) (.proj 1)) (.proj 1)

theorem appendAtEval (f : PR 3) (w cfg : Nat) :
    test (appendAt f) w cfg = run3 f w (test (tableAt f) w cfg) cfg := by
  unfold test appendAt
  rw [runThree,runTwo]
  rfl

theorem tableAtExact (f : PR 3) (cfg : Nat) (P : Nat → Nat → Prop)
    (localCorrect : ∀ w t, OnTable P w t → P w (run3 f w t cfg))
    (n : Nat) : OnTable P n (test (tableAt f) n cfg) := by
  induction n with
  | zero => intro j h; omega
  | succ n ih =>
    intro j lt
    let t := test (tableAt f) n cfg
    change P j (inspectWord ((pushAt f).eval (cons t (cons n (cons cfg Fin.elim0)))) (n+1-(j+1)))
    rw [pushAt,runPush,runThree]
    change P j (inspectWord (encode (run3 f n t cfg) t+1) (n+1-(j+1)))
    by_cases same : j = n
    · subst j
      rw [Nat.sub_self,pickHead]
      exact localCorrect n t ih
    · have a : j < n := by omega
      rw [show n+1-(j+1) = n-(j+1)+1 by omega,pickTail]
      exact ih j a

theorem courseAtExact (f : PR 3) (cfg : Nat) (P : Nat → Nat → Prop)
    (localCorrect : ∀ w t, OnTable P w t → P w (run3 f w t cfg)) (w : Nat) :
    P w (test (appendAt f) w cfg) := by
  rw [appendAtEval]
  exact localCorrect w _ (tableAtExact f cfg P localCorrect w)

#print axioms courseAtExact
end StockIndexedUnifiedPRTableAt
