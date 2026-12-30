import SourceProofTransport.Indexed.StockIndexedSourcePRContext

set_option warningAsError true
set_option autoImplicit false

namespace StockIndexedSourcePRInsert
open Aperture.Bridge Aperture.Code Aperture.Batch
open Z3Source
open StockIndexedUnifiedPRScaffold (vec)
open StockIndexedUnifiedPRPaint (pushPR runPush)
open StockIndexedUnifiedPRArithmetic
open StockIndexedUnifiedPRTable
open StockIndexedUnifiedPRTableAt
open StockIndexedSourcePRContext (pairShrink)

def Word : Option (List Nat) → Nat
  | none => 0
  | some q => vec q+1

def step : PR 3 :=
  let key := PR.proj 0
  let t := PR.proj 1
  let x := PR.proj 2
  let a := one first key
  let k := one second key
  let elts := one pred a
  let v := one first elts
  let r := one second elts
  let earlier := priorPR key (pair r (one pred k)) t
  chooseZero k (inc (pushPR x a))
    (chooseZero a .zero (chooseZero earlier .zero (inc (pushPR v (one pred earlier)))))

def model (key tab x : Nat) : Nat :=
  let p := decode key
  let a := p.1
  let k := p.2
  let elts := decode (a-1)
  let earlier := inspectWord tab (key-(encode elts.2 (k-1)+1))
  if k=0 then encode x a+2 else if a=0 then 0
  else if earlier=0 then 0 else encode elts.1 (earlier-1)+2

theorem modelRun (key tab x : Nat) : run3 step key tab x=model key tab x := by
  unfold run3 step model
  simp only [runChoose,runInc,runPush,runOne,runFirst,runSecond,runPred,runPair,priorEval,PR.eval]
  rfl

def Rel (x key r : Nat) : Prop :=
  ∀ (xs : List Nat) (k : Nat), encode (vec xs) k=key → r=Word (insertAt? k x xs)

theorem localStep (x key t : Nat) (pre : OnTable (Rel x) key t) :
    Rel x key (run3 step key t x) := by
  intro xs k ek
  subst key
  rw [modelRun]
  cases k with
  | zero => simp [model,decoded,Word,insertAt?,vec]
  | succ j =>
    cases xs with
    | nil => simp [model,decoded,vec,Word,insertAt?]
    | cons xh tail =>
      have lt : encode (vec tail) j < encode (vec (xh::tail)) (j+1) :=
        pairShrink _ _ _ _ (Nat.lt_succ_of_le (leEncodeRight xh (vec tail))) (by omega)
      have result := pre _ lt tail j rfl
      change inspectWord t (encode (encode xh (vec tail)+1) (j+1)-(encode (vec tail) j+1)) = _ at result
      cases e : insertAt? j x tail <;>
        simp [model,decoded,vec,Word,insertAt?,e,result]

def insertPR : PR 2 := appendAt step

theorem vectorExact (x : Nat) (xs : List Nat) (k : Nat) :
    test insertPR (encode (vec xs) k) x=Word (insertAt? k x xs) :=
  courseAtExact step x (Rel x) (localStep x) _ xs k rfl

theorem mapInsert {α β : Type} (f : α→β) (k : Nat) (v : α) (xs : List α) :
    insertAt? k (f v) (xs.map f) = (insertAt? k v xs).map (List.map f) := by
  induction k generalizing xs with
  | zero => rfl
  | succ k ih =>
    cases xs with
    | nil => rfl
    | cons x xs => simp [List.map_cons,insertAt?,ih,Option.map_map,Function.comp_def]

#print axioms vectorExact
#print axioms mapInsert
end StockIndexedSourcePRInsert
