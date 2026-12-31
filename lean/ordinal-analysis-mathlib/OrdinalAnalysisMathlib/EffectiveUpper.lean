import Mathlib.Computability.RecursiveIn
import OrdinalAnalysisMathlib.RelativeComputability
import OrdinalAnalysis.EffectivePosition
set_option autoImplicit false
namespace OrdinalAnalysisMathlib.EffectiveRanks
open OrdinalAnalysis EffectivePosition RelativeComputability
open Primrec Encodable Computable

def failIter (lt : Nat→Nat→Prop) [DecidableRel lt] (xs : List Nat) (n : Nat) : Option Nat :=
  n.rec none (fun i a => a <|> if lt (lookup xs (i+1)) (lookup xs i) then none else some i)

theorem failIter_eq (lt : Nat→Nat→Prop) [DecidableRel lt] (xs : List Nat) (n : Nat) :
    failIter lt xs n=(List.range n).find? (fun i => decide (¬lt (lookup xs (i+1)) (lookup xs i))) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ,List.find?_append,←ih]
    simp [failIter]


theorem findFailure_computable (lt : Nat→Nat→Prop) [DecidableRel lt]
    (hc : Computable₂ (fun x y => decide (lt x y))) :
    Computable (FinitePosition.findFailure lt) := by
  have len : Primrec (fun xs : List Nat => xs.length-1) :=
    Primrec.nat_sub.comp Primrec.list_length (Primrec.const 1)
  have ix : Computable (fun p : List Nat × (Nat×Option Nat) => p.2.1) :=
    (Primrec.fst.comp Primrec.snd).to_comp
  have last : Computable (fun p : List Nat × (Nat×Option Nat) => lookup p.1 p.2.1) :=
    (Primrec.list_getD 0).to_comp.comp Computable.fst ix
  have next : Computable (fun p : List Nat × (Nat×Option Nat) => lookup p.1 (p.2.1+1)) :=
    (Primrec.list_getD 0).to_comp.comp Computable.fst (Primrec.succ.to_comp.comp ix)
  have choose : Computable (fun p : List Nat × (Nat×Option Nat) =>
      if lt (lookup p.1 (p.2.1+1)) (lookup p.1 p.2.1) then none else some p.2.1) :=
    (Computable.cond (hc.comp next last) (Computable.const none) (Computable.option_some.comp ix)).of_eq
      (by intro p; simp)
  have step : Computable₂ (fun (xs : List Nat) (p : Nat×Option Nat) =>
      p.2 <|> if lt (lookup xs (p.1+1)) (lookup xs p.1) then none else some p.1) :=
    (Primrec.option_orElse.to_comp.comp (Computable.snd.comp Computable.snd) choose).to₂
  have iter : Computable (fun xs : List Nat => failIter lt xs (xs.length-1)) :=
    Computable.nat_rec len.to_comp (Computable.const none) step
  exact iter.of_eq (by intro xs; rw [failIter_eq]; rfl)

def rawBounded (lt : Nat→Nat→Prop) [DecidableRel lt] (b : Nat→Nat)
    (t : RawTrace) : Option (List Nat)×Nat :=
  if t.length=0 then (some [0,1],0)
  else if t.length=1 then
    (some (FinitePosition.secondBatch (b (lookup ((t[0]?.getD ([],[])).2) 1))).val,0)
  else
    (none,(FinitePosition.findFailure lt ((t[0]?.getD ([],[])).2++(t[1]?.getD ([],[])).2)).getD 0)

theorem secondBatch_prim : Primrec (fun n => (FinitePosition.secondBatch n).val) := by
  have h : Primrec (fun n : Nat => (List.range (n+1)).map (fun i => 2+i)) :=
    Primrec.list_map (Primrec.list_range.comp Primrec.succ)
      (Primrec.nat_add.comp (Primrec.const 2) Primrec.snd)
  exact h.of_eq (by
    intro n
    change _ = List.range' 2 (n+1)
    rw [List.range_eq_range',List.map_add_range'])

theorem rawBounded_computable {O : Set (Nat→.Nat)} (lt : Nat→Nat→Prop) [DecidableRel lt]
    (hc : Computable₂ (fun x y => decide (lt x y))) (b : Nat→Nat)
    (hb : ComputableIn O b) : ComputableIn O (rawBounded lt b) := by
  have len : Primrec (List.length : RawTrace→Nat) := Primrec.list_length
  have r0 : Primrec (fun t : RawTrace => (t[0]?.getD ([],[])).2) :=
    Primrec.snd.comp ((Primrec.list_getD ([],[])).comp Primrec.id (Primrec.const 0))
  have r1 : Primrec (fun t : RawTrace => (t[1]?.getD ([],[])).2) :=
    Primrec.snd.comp ((Primrec.list_getD ([],[])).comp Primrec.id (Primrec.const 1))
  have arg : Primrec (fun t : RawTrace => lookup ((t[0]?.getD ([],[])).2) 1) :=
    (Primrec.list_getD 0).comp r0 (Primrec.const 1)
  have bval : ComputableIn O (fun t : RawTrace => b (lookup ((t[0]?.getD ([],[])).2) 1)) :=
    comp hb arg.computableIn
  have askPR : Primrec (fun n : Nat => some (FinitePosition.secondBatch n).val) :=
    (Primrec.option_some (α := List Nat)).comp secondBatch_prim
  have askC : ComputableIn O (fun t : RawTrace => some (FinitePosition.secondBatch (b (lookup ((t[0]?.getD ([],[])).2) 1))).val) :=
    @RelativeComputability.prim_comp RawTrace Nat (Option (List Nat)) _ _ _ O _ _ askPR bval
  have ask : ComputableIn O (fun t : RawTrace =>
      (some (FinitePosition.secondBatch (b (lookup ((t[0]?.getD ([],[])).2) 1))).val,(0 : Nat))) :=
    RelativeComputability.pair askC (ComputableIn.const 0)
  have out : ComputableIn O (fun t : RawTrace =>
      ((none : Option (List Nat)),(FinitePosition.findFailure lt ((t[0]?.getD ([],[])).2++(t[1]?.getD ([],[])).2)).getD 0)) :=
    RelativeComputability.pair (ComputableIn.const (none : Option (List Nat))) (prim_comp
      (Primrec.option_getD.comp Primrec.id (Primrec.const 0))
      (comp (findFailure_computable lt hc).computableIn (Primrec.list_append.comp r0 r1).computableIn))
  have test0 : Primrec (fun t : RawTrace => decide (t.length=0)) :=
    (Primrec.eq.comp len (Primrec.const 0)).decide
  have test1 : Primrec (fun t : RawTrace => decide (t.length=1)) :=
    (Primrec.eq.comp len (Primrec.const 1)).decide
  have choose : Primrec (fun p : Bool×((Option (List Nat)×Nat)×(Option (List Nat)×Nat)) =>
      if p.1 then p.2.1 else p.2.2) := by
    exact (Primrec.cond Primrec.fst (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).of_eq
      fun p => by cases p.1 <;> rfl
  have inner := prim_comp choose (RelativeComputability.pair test1.computableIn (RelativeComputability.pair ask out))
  have outer := prim_comp choose (RelativeComputability.pair test0.computableIn (RelativeComputability.pair (ComputableIn.const (some [0,1],0)) inner))
  unfold rawBounded
  simpa only [Function.comp_apply,Prod.fst,Prod.snd,decide_eq_true_eq] using outer

theorem rawBounded_matches (lt : Nat→Nat→Prop) [DecidableRel lt] (b : Nat→Nat)
    (t : (ReadingAdversary.batchProblem lt).Transcript) :
    rawBounded lt b (erase t) =
      (match FinitePosition.strategy lt b t with
       | .request q => (some q.val,0)
       | .answer i => (none,i)) := by
  cases t with
  | nil => rfl
  | cons a t =>
    cases t with
    | nil => rfl
    | cons b t => rfl

def swapIdxRaw (i : Nat) : Nat := if i=0 then 1 else if i=1 then 0 else i

def swapRaw (xs : List Nat) : List Nat :=
  if xs.length<2 then xs else lookup xs 1::lookup xs 0::xs.drop 2

theorem swapIdxRaw_prim : Primrec swapIdxRaw :=
  Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 0)) (Primrec.const 1)
    (Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 1)) (Primrec.const 0) Primrec.id)

theorem swapRaw_prim : Primrec swapRaw := by
  have i1 : Primrec (fun xs : List Nat => lookup xs 1) :=
    (Primrec.list_getD 0).comp Primrec.id (Primrec.const 1)
  have i0 : Primrec (fun xs : List Nat => lookup xs 0) :=
    (Primrec.list_getD 0).comp Primrec.id (Primrec.const 0)
  have tail : Primrec (fun xs : List Nat => xs.drop 2) :=
    Primrec.list_drop.comp (Primrec.const 2) Primrec.id
  exact Primrec.ite (Primrec.nat_lt.comp Primrec.list_length (Primrec.const 2)) Primrec.id
    (Primrec.list_cons.comp i1 (Primrec.list_cons.comp i0 tail))

def rawReplies (t : RawTrace) : List Nat := t.map (fun qr => qr.2.headD 0)

theorem rawReplies_prim : Primrec rawReplies := by
  have h : Primrec (fun p : RawTrace×(List Nat×List Nat) => p.2.2.headD 0) :=
    ((Primrec.list_getD 0).comp (Primrec.snd.comp Primrec.snd) (Primrec.const 0)).of_eq
      (by intro p; rcases p with ⟨_,_,xs⟩; cases xs <;> rfl)
  exact Primrec.list_map Primrec.id h.to₂

def rawSingleRequest (t : RawTrace) : Option (List Nat)×Nat :=
  (some [swapIdxRaw t.length],0)

def rawSingle (lt : Nat→Nat→Prop) [DecidableRel lt] (t : RawTrace) : Option (List Nat)×Nat :=
  if t.length<2 then rawSingleRequest t
  else match FinitePosition.findFailure lt (swapRaw (rawReplies t)) with
    | none => rawSingleRequest t
    | some i => (none,i)

theorem rawSingleRequest_prim : Primrec rawSingleRequest :=
  (Primrec.option_some.comp (Primrec.list_cons.comp (swapIdxRaw_prim.comp Primrec.list_length)
    (Primrec.const []))).pair (Primrec.const 0)

theorem rawSingle_computable (lt : Nat→Nat→Prop) [DecidableRel lt]
    (hc : Computable₂ (fun x y => decide (lt x y))) :
    Computable (rawSingle lt) := by
  have fail : Computable (fun t : RawTrace => FinitePosition.findFailure lt (swapRaw (rawReplies t))) :=
    (findFailure_computable lt hc).comp (swapRaw_prim.comp rawReplies_prim).to_comp
  have ans : Computable₂ (fun (_ : RawTrace) (i : Nat) => ((none : Option (List Nat)),i)) :=
    ((Primrec.const (none : Option (List Nat))).pair Primrec.snd).to_comp.to₂
  let out := Computable.option_casesOn fail rawSingleRequest_prim.to_comp ans
  have test : Primrec (fun t : RawTrace => decide (t.length<2)) :=
    (Primrec.nat_lt.comp Primrec.list_length (Primrec.const 2)).decide
  exact (Computable.cond test.to_comp rawSingleRequest_prim.to_comp out).of_eq (by
    intro t
    by_cases h : t.length<2 <;> simp [h,rawSingle]
    cases FinitePosition.findFailure lt (swapRaw (rawReplies t)) <;> rfl)

#print axioms rawSingle_computable
#print axioms rawBounded_matches
#print axioms findFailure_computable
#print axioms rawBounded_computable
end OrdinalAnalysisMathlib.EffectiveRanks
