import SourceProofTransport.Indexed.StockIndexedUnifiedPRScaffold

set_option warningAsError true
set_option autoImplicit false

namespace StockIndexedUnifiedPRScope
open Aperture.Bridge Aperture.Code Aperture.Batch
open RichGentzen StockIndexedCutTree
open StockIndexedUnifiedPRScaffold (vec valuePR valueExact)

abbrev BindWord := Nat × Nat

def bindSerial (x : BindWord) : Nat := encode x.1 x.2

def choose (key base : Nat) : List BindWord → Nat
  | [] => base
  | b::tail => if b.1 = key then b.2 else choose key base tail

def lookupStep : PR 6 :=
  let current := valuePR (sub (.proj 2) (inc (.proj 1))) (.proj 3)
  eqIf (one first current) (.proj 4) (one second current) (.proj 0)

def scopePR : PR 5 := .recN (.proj 3) lookupStep

def run5 (p : PR 5) (fuel width rho key fallback : Nat) : Nat :=
  p.eval (cons fuel (cons width (cons rho (cons key (cons fallback Fin.elim0)))))

private theorem scopeStepExact (prior i key fallback : Nat) (r : List BindWord)
    (lt : r.length-(i+1) < r.length) :
    lookupStep.eval (cons prior (cons i (cons r.length
      (cons (vec (r.map bindSerial)) (cons key (cons fallback Fin.elim0)))))) =
      if r[r.length-(i+1)].1 = key then r[r.length-(i+1)].2 else prior := by
  have current : (valuePR (sub (.proj 2) (inc (.proj 1))) (.proj 3) : PR 6).eval
      (cons prior (cons i (cons r.length (cons (vec (r.map bindSerial)) (cons key (cons fallback Fin.elim0)))))) =
      bindSerial r[r.length-(i+1)] := by
    rw [valueExact _ _ _ (r.map bindSerial) rfl,runSub,runInc]
    change ((r.map bindSerial)[r.length-(i+1)]?).getD 0 = _
    rw [List.getElem?_map,List.getElem?_eq_getElem lt]
    rfl
  unfold lookupStep
  dsimp only
  rw [runEq,runOne,runOne,runFirst,runSecond,current]
  change (if (decode (bindSerial r[r.length-(i+1)])).1 = key
    then (decode (bindSerial r[r.length-(i+1)])).2 else prior) = _
  simp [bindSerial,decoded]

theorem scopeSuffix (r : List BindWord) (key fallback i : Nat) (room : i ≤ r.length) :
    run5 scopePR i r.length (vec (r.map bindSerial)) key fallback =
      choose key fallback (r.drop (r.length-i)) := by
  induction i with
  | zero =>
    change fallback = _
    simp [choose,List.drop_eq_nil_of_le (Nat.le_refl r.length)]
  | succ i ih =>
    let j := r.length-(i+1)
    have lt : j < r.length := by omega
    have rest : j+1 = r.length-i := by omega
    let roster := vec (r.map bindSerial)
    change lookupStep.eval
      (cons (run5 scopePR i r.length roster key fallback)
        (cons i (cons r.length (cons roster (cons key (cons fallback Fin.elim0)))))) = _
    rw [scopeStepExact _ _ _ _ r lt,ih (by omega)]
    change (if r[j].1 = key then r[j].2 else choose key fallback (r.drop (r.length-i))) =
      choose key fallback (r.drop j)
    rw [List.drop_eq_getElem_cons lt,choose,rest]

def boundWords {k : Nat} (codeTerm : E → Nat) (rho : StockScopeReady.Ren k) : List BindWord :=
  rho.map (fun b => ⟨encode b.sort b.key,codeTerm b.term⟩)

private theorem pairKeyEq (a b c d : Nat) :
    encode a b = encode c d ↔ (a,b) = (c,d) := by
  constructor
  · intro h
    simpa only [decoded] using congrArg decode h
  · intro e
    exact congrArg (fun p : Nat × Nat => encode p.1 p.2) e

theorem exactChoice {k : Nat} (codeTerm : E → Nat) (rho : StockScopeReady.Ren k) (s key : Nat) :
    choose (encode s key) (codeTerm (.p s key)) (boundWords codeTerm rho) =
      codeTerm (StockScopeReady.lookup rho s key) := by
  induction rho with
  | nil => rfl
  | cons b tail ih =>
    simp only [boundWords,List.map_cons,choose,StockScopeReady.lookup,pairKeyEq]
    by_cases hit : (b.sort,b.key) = (s,key)
    · simp [hit]
    · simpa [hit,boundWords] using ih

/-- Actual typed finite nominal lookup, in exact nearest-owner order.
Same printed term never authorizes the other key. The term codec is an
explicit parameter; no generic recursive provider is present. -/
theorem scopeLookupExact {k : Nat} (codeTerm : E → Nat) (rho : StockScopeReady.Ren k) (s key : Nat) :
    let r := boundWords codeTerm rho
    run5 scopePR r.length r.length (vec (r.map bindSerial)) (encode s key) (codeTerm (.p s key)) =
      codeTerm (StockScopeReady.lookup rho s key) := by
  dsimp only
  rw [scopeSuffix _ _ _ _ (Nat.le_refl _),Nat.sub_self,List.drop_zero,exactChoice]

#print axioms scopeLookupExact
end StockIndexedUnifiedPRScope
