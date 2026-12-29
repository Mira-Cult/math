import SourceProofTransport.Indexed.StockIndexedUnifiedPRArithmetic

set_option warningAsError true
set_option autoImplicit false

namespace StockIndexedUnifiedPRTable
open Aperture.Bridge Aperture.Code Aperture.Batch
open StockIndexedUnifiedPRScaffold (vec valuePR valueExact nodeCode)
open StockIndexedUnifiedPRPaint (pushPR runPush)
open StockIndexedUnifiedPRArithmetic (inspectWord inspectVec inspectNode valueRun)

def priorPR {n : Nat} (here child table : PR n) : PR n :=
  valuePR (sub here (inc child)) table

theorem priorEval {n : Nat} (here child table : PR n) (args : Fin n → Nat) :
    (priorPR here child table).eval args =
      inspectWord (table.eval args) (here.eval args-(child.eval args+1)) := by
  rw [priorPR,valueRun,runSub,runInc]

def pushStep (step : PR 2) : PR 2 :=
  pushPR (two step (.proj 1) (.proj 0)) (.proj 0)

/-- Collect results at predecessor codes 0 .. n-1, most recent first. -/
def tablePR (step : PR 2) : PR 1 := .recN .zero (pushStep step)

def runTable (step : PR 2) (n : Nat) : Nat := Aperture.Code.unary (tablePR step) n

def appendPR (step : PR 2) : PR 1 := two step (.proj 0) (one (tablePR step) (.proj 0))

theorem appendEval (step : PR 2) (x : Nat) :
    Aperture.Code.unary (appendPR step) x = test step x (runTable step x) := by
  unfold Aperture.Code.unary appendPR runTable
  rw [runTwo,runOne]
  rfl

def OnTable (P : Nat → Nat → Prop) (n packet : Nat) : Prop :=
  ∀ j, j < n → P j (inspectWord packet (n-(j+1)))

theorem triLower (n : Nat) : n ≤ tri n := by
  cases n with
  | zero => exact Nat.zero_le _
  | succ n => simp [tri]

theorem leEncodeLeft (a b : Nat) : a ≤ encode a b := by
  unfold encode
  have h := triLower (a+b)
  omega

theorem leEncodeRight (a b : Nat) : b ≤ encode a b := by unfold encode; omega

theorem inVecStrict (x : Nat) (xs : List Nat) (m : x ∈ xs) : x < vec xs := by
  induction xs with
  | nil => simp at m
  | cons y t ih =>
    rcases List.mem_cons.mp m with rfl | m
    · exact Nat.lt_succ_of_le (leEncodeLeft x (vec t))
    · exact Nat.lt_of_lt_of_le (ih m) (Nat.le_succ_of_le (leEncodeRight y (vec t)))

theorem inNodeStrict (tag x : Nat) (xs : List Nat) (m : x ∈ xs) : x < nodeCode tag xs :=
  inVecStrict x (tag::xs) (List.mem_cons_of_mem tag m)

theorem vecSurj (n : Nat) : ∃ xs, vec xs = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => exact ⟨[],rfl⟩
    | succ m =>
      let p := decode m
      have same : encode p.1 p.2 = m := encoded m
      have small : p.2 < m+1 := by
        have le := leEncodeRight p.1 p.2
        omega
      obtain ⟨xs,h⟩ := ih p.2 small
      exact ⟨p.1::xs,by rw [vec,h,same]⟩

theorem pickHead (a b : Nat) : inspectWord (encode a b + 1) 0 = a := by
  obtain ⟨xs,e⟩ := vecSurj b
  rw [← e]
  change inspectWord (vec (a::xs)) 0 = a
  rw [inspectVec]
  rfl

theorem pickTail (a b i : Nat) :
    inspectWord (encode a b+1) (i+1) = inspectWord b i := by
  obtain ⟨xs,e⟩ := vecSurj b
  rw [← e]
  change inspectWord (vec (a::xs)) (i+1) = inspectWord (vec xs) i
  rw [inspectVec,inspectVec]
  rfl

theorem tableExact (step : PR 2) (P : Nat → Nat → Prop)
    (localCorrect : ∀ n t, OnTable P n t → P n (test step n t))
    (n : Nat) : OnTable P n (runTable step n) := by
  induction n with
  | zero => intro j h; omega
  | succ n ih =>
    intro j lt
    let t := runTable step n
    change P j (inspectWord ((pushStep step).eval (cons t (cons n Fin.elim0))) (n+1-(j+1)))
    rw [pushStep,runPush,runTwo]
    change P j (inspectWord (encode (test step n t) t+1) (n+1-(j+1)))
    by_cases same : j = n
    · subst j
      rw [Nat.sub_self,pickHead]
      exact localCorrect n t ih
    · have a : j < n := by omega
      rw [show n+1-(j+1) = n-(j+1)+1 by omega,pickTail]
      exact ih j a

theorem courseCorrect (step : PR 2) (P : Nat → Nat → Prop)
    (localCorrect : ∀ n t, OnTable P n t → P n (test step n t))
    (n : Nat) : P n (Aperture.Code.unary (appendPR step) n) := by
  rw [appendEval]
  exact localCorrect n _ (tableExact step P localCorrect n)

#print axioms courseCorrect
end StockIndexedUnifiedPRTable
