import GuardedSequent.Core.Phase
import ArithmeticCalculus.Embedding
/-! Literal cut-free counterexample repair. The initial stock proof
uses one comprehension cut; no such rule is available on the right. -/
namespace RichGentzen.Example
open Signed
open Z3Source in
def stockSentence : Fm := .ex .real (.eq .real (.setVar .nat 0) (.setVar .nat 0))

open Z3Source in
def stockTree : Pf :=
  Pf.letSet .nat .bot ⟨[],[stockSentence]⟩
    (.wkL (specFormula .nat .bot)
      (.exR .real (.eq .real (.setVar .nat 0) (.setVar .nat 0))
        (.setVar .nat 0) (.eqRefl .real (.setVar .nat 0))))

open Z3Source in
theorem source : infer Ctx.z2 stockTree = some ⟨[],[stockSentence]⟩ := by decide

def empty : E := .abs 0 .bot

/-- Bound P is the last open predicate; u,v are number slots 1 and 0. -/
def inv : E := .all 0 (.all 0
  (.arr (.eq (.slot 1) (.slot 0)) (.iff (.ap (.slot 2) (.slot 1)) (.ap (.slot 2) (.slot 0)))))

def inductiveP : E := .conj (.ap (.slot 0) .zero)
  (.all 0 (.arr (.ap (.slot 1) (.slot 0)) (.ap (.slot 1) (.succ (.slot 0)))))

def natGuard (j : Nat) : E :=
  .all 1 (.arr (.conj inv inductiveP) (.ap (.slot 0) (.slot (j+1))))

def eqZero : E := .conj (natGuard 1) (.conj (natGuard 0) (.eq (.slot 1) (.slot 0)))

def good (g : E) : E := .all 0 (.all 0
   (.arr g (.iff (.ap (.slot 2) (.slot 1)) (.ap (.slot 2) (.slot 0)))))

def sentence (g : E) : E := .ex 1 (.conj (good g) (good g))

variable {k : Nat} {C : Br} {a b x y : E}

theorem impF (h : neg (.arr a b) ∈ C)
    (g : CF k (neg b :: pos a :: pos (.neg b) :: pos (.conj a (.neg b)) :: C)) :
    CF k C :=
  .notF h (.andT (by exact List.mem_cons_self) (.notT (by exact List.Mem.tail _ List.mem_cons_self) g))

theorem emptyImp (h : neg (.arr (.ap empty x) b) ∈ C) : CF k C := by
  apply impF h
  apply Proves.betaT (s := 0) (a := .bot) (t := x)
  · exact List.Mem.tail _ List.mem_cons_self
  · exact .bot List.mem_cons_self

theorem emptyIff (h : neg (.iff (.ap empty x) (.ap empty y)) ∈ C) : CF k C :=
  .andF h (emptyImp List.mem_cons_self) (emptyImp List.mem_cons_self)

/-- The unused guard may itself be arbitrarily impredicative. -/
theorem emptyGood (g : E) (h : neg (E.plug empty 0 (good g)) ∈ C) : CF k C := by
  unfold good E.iff E.arr at h
  simp only [E.plug] at h
  apply Proves.fresh h (Nat.le_refl _)
  apply Proves.fresh List.mem_cons_self (Nat.le_refl _)
  simp only [E.plug, ↓reduceIte, Nat.reduceEqDiff]
  apply impF List.mem_cons_self
  apply emptyIff List.mem_cons_self

theorem repair (g : E) (hk : 1 < k) : CF k [neg (sentence g)] := by
  apply Proves.notF List.mem_cons_self
  apply Proves.allT List.mem_cons_self (OK.abs (s := 0) hk OK.bot)
  apply Proves.notT List.mem_cons_self
  exact .andF List.mem_cons_self (emptyGood g List.mem_cons_self) (emptyGood g List.mem_cons_self)

theorem targetTyped : OK 2 [] (sentence eqZero) .fm := by
  unfold sentence good eqZero natGuard inv inductiveP E.ex E.iff E.arr
  repeat
    first
    | apply OK.neg
    | apply OK.conj
    | apply OK.all
    | apply OK.eq
    | apply OK.succ
    | apply OK.zero
    | exact OK.ap (s := 0) (by apply OK.slot <;> decide)
        (by first | apply OK.slot <;> decide | apply OK.zero <;> decide | apply OK.succ; apply OK.slot <;> decide)
    | apply OK.slot
    | decide

theorem target : CF 2 [neg (sentence eqZero)] := repair _ (by decide)

#print axioms source
#print axioms targetTyped
#print axioms target
end RichGentzen.Example
