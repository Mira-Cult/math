import OpenTraversalLabelPR

/-! Finite pair diagrams for recursive BH comparisons. Instead of
sorting or enumerating equality partitions, assign each argument
the number of strictly smaller argument occurrences in the two lists.
Equal arguments get equal ranks, strict comparisons get strict ranks;
repeated occurrences do not matter. The bounded computation is
primitive recursive relative to the already computed child comparison. -/
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option linter.unusedSimpArgs false
namespace NativeLongAsk.OrderSemantic.OpenAggregate
open NativeLongAsk OrdinalAnalysis
open NativeLongAsk.ReceiptProofPlan.Numeric
open TraversalPositionHost TraversalPosition TraversalPathHost TraversalPath
open Aperture.Bridge Aperture.Code Aperture.Batch Aperture.KB Aperture.MarkerAddress

def threeComp {n : Nat} (p : PR 3) (a b c : PR n) : PR n :=
  .comp p (Fin.cases a (Fin.cases b (Fin.cases c Fin.elim0)))

def eval3 (p : PR 3) (a b c : Nat) := p.eval (cons a (cons b (cons c Fin.elim0)))

theorem threeCompExact {n : Nat} (p : PR 3) (a b c : PR n) (xs : Fin n→Nat) :
    (threeComp p a b c).eval xs=eval3 p (a.eval xs) (b.eval xs) (c.eval xs) := by
  unfold threeComp eval3
  change p.eval _=p.eval _
  congr 1
  funext i
  refine Fin.cases ?_ (fun i=>Fin.cases ?_ (fun i=>Fin.cases ?_ (fun i=>nomatch i) i) i) i <;> rfl

/-- Count occurrences of members strictly below the point. Inputs:
length, packed word, point, comparison context. -/
def rankCountPR (p : PR 3) : PR 4 :=
  .recN .zero (add (.proj 0) (eqIf
    (threeComp p (two tupleLookup (.proj 1) (.proj 2)) (.proj 3) (.proj 4))
    (constant 1) (constant 1) .zero))

def rankCount (p : PR 3) (w : List Nat) (point context : Nat) (n : Nat) : Nat :=
  ((List.range n).map (fun i=>if eval3 p ((w[i]?).getD 0) point context=1 then 1 else 0)).sum

theorem rankCountPRExact (p : PR 3) (w : List Nat) (point context n : Nat) :
    eval4 (rankCountPR p) n (pack w) point context=rankCount p w point context n := by
  induction n with
  | zero=>rfl
  | succ n ih=>
    change (add (.proj 0) (eqIf
      (threeComp p (two tupleLookup (.proj 1) (.proj 2)) (.proj 3) (.proj 4))
      (constant 1) (constant 1) .zero) : PR 5).eval
      (cons (eval4 (rankCountPR p) n (pack w) point context)
        (cons n (cons (pack w) (cons point (cons context Fin.elim0)))))=_
    rw [runAdd,runEq,threeCompExact,runTwo,runConstant]
    change eval4 (rankCountPR p) n (pack w) point context+
      (if eval3 p (test tupleLookup n (pack w)) point context=1 then 1 else 0)=_
    rw [ih,tupleLookupExact]
    unfold rankCount
    rw [List.range_succ,List.map_append,List.sum_append]
    simp

def occurrenceRank (R : Nat→Nat→Prop) [DecidableRel R] (w : List Nat) (x : Nat) : Nat :=
  (w.filter (fun y=>decide (R y x))).length

theorem occurrenceRankMono (R : Nat→Nat→Prop) [DecidableRel R] (w : List Nat)
    (trans : ∀ {x y z},R x y→R y z→R x z) {a b : Nat} (hab : R a b) :
    occurrenceRank R w a≤occurrenceRank R w b := by
  induction w with
  | nil=>exact Nat.le_refl _
  | cons x xs ih=>
    by_cases h : R x a
    · have h':=trans h hab
      simpa [occurrenceRank,h,h'] using ih
    · by_cases h':R x b
      · simp [occurrenceRank,h,h'] at *;omega
      · simpa [occurrenceRank,h,h'] using ih

theorem occurrenceRankStrict (R : Nat→Nat→Prop) [DecidableRel R] (w : List Nat)
    (irr : ∀ x,¬R x x) (trans : ∀ {x y z},R x y→R y z→R x z)
    {a b : Nat} (ha : a∈w) (hab : R a b) :
    occurrenceRank R w a<occurrenceRank R w b := by
  induction w with
  | nil=>simp at ha
  | cons x xs ih=>
    rcases List.mem_cons.mp ha with rfl|ha
    · have mono:=occurrenceRankMono R xs trans hab
      simp [occurrenceRank,irr,hab] at *;omega
    · have lt:=ih ha
      by_cases h : R x a
      · have h':=trans h hab
        simpa [occurrenceRank,h,h'] using lt
      · by_cases h':R x b
        · simp [occurrenceRank,h,h'] at *;omega
        · simpa [occurrenceRank,h,h'] using lt

theorem occurrenceRankReflect (R : Nat→Nat→Prop) [DecidableRel R] (w : List Nat)
    (irr : ∀ x,¬R x x) (trans : ∀ {x y z},R x y→R y z→R x z)
    {a b : Nat} (ha : a∈w) (hb : b∈w)
    (total : a=b∨R a b∨R b a) :
    occurrenceRank R w a<occurrenceRank R w b↔R a b := by
  constructor
  · intro h
    rcases total with rfl|h'|h'
    · exact (Nat.lt_irrefl _ h).elim
    · exact h'
    · have lt:=occurrenceRankStrict R w irr trans hb h'
      omega
  · exact occurrenceRankStrict R w irr trans ha

theorem rankCountFilter (p : PR 3) (w : List Nat) (x c n : Nat) (hn : n≤w.length) :
    rankCount p w x c n=occurrenceRank (fun a b=>eval3 p a b c=1) (w.take n) x := by
  induction n with
  | zero=>rfl
  | succ n ih=>
    have ht : n<w.length:=by omega
    have e : rankCount p w x c (n+1)=rankCount p w x c n+
        (if eval3 p ((w[n]?).getD 0) x c=1 then 1 else 0) := by
      unfold rankCount
      rw [List.range_succ,List.map_append,List.sum_append];simp
    rw [e,ih (by omega),List.take_succ_eq_append_getElem ht]
    unfold occurrenceRank
    rw [List.filter_append,List.length_append]
    simp [List.getElem?_eq_getElem ht]
    by_cases h:eval3 p w[n] x c=1 <;> simp [h]

/-- Pair ranks count multiplicity in the concatenated two support lists.
The map for either tuple preserves equality and strict order with
respect to every member of both lists. -/
def pairRank (p : PR 3) (w z : List Nat) (x c : Nat) : Nat :=
  rankCount p w x c w.length+rankCount p z x c z.length

theorem pairRankExact (p : PR 3) (w z : List Nat) (x c : Nat) :
    pairRank p w z x c=occurrenceRank (fun a b=>eval3 p a b c=1) (w++z) x := by
  unfold pairRank
  rw [rankCountFilter _ _ _ _ _ (Nat.le_refl _),rankCountFilter _ _ _ _ _ (Nat.le_refl _)]
  simp [occurrenceRank]

def mapRankStep (p : PR 3) : PR 5 :=
  let w : PR 5 := .proj 2
  let z : PR 5 := .proj 3
  let c : PR 5 := .proj 4
  let i := sub (width w) (inc (.proj 1))
  let x := two tupleLookup i w
  let r := add (PR.comp (rankCountPR p) (Fin.cases (width w) (Fin.cases w (Fin.cases x (Fin.cases c Fin.elim0)))))
    (PR.comp (rankCountPR p) (Fin.cases (width z) (Fin.cases z (Fin.cases x (Fin.cases c Fin.elim0)))))
  inc (pair r (.proj 0))

def mapRankPR (p : PR 3) : PR 4 := .recN .zero (mapRankStep p)

theorem mapRankPRExact (p : PR 3) (w z : List Nat) (c n : Nat) (hn : n≤w.length) :
    eval4 (mapRankPR p) n (pack w) (pack z) c=
      pack ((w.drop (w.length-n)).map (fun x=>pairRank p w z x c)) := by
  induction n with
  | zero=>
    change 0=pack ((w.drop (w.length-0)).map _)
    simp [pack]
  | succ n ih=>
    change (mapRankStep p).eval
      (cons (eval4 (mapRankPR p) n (pack w) (pack z) c)
        (cons n (cons (pack w) (cons (pack z) (cons c Fin.elim0)))))=_
    unfold mapRankStep
    simp only [runInc,runPair,runAdd,eval4Comp,runTwo,runSub,TraversalPositionHost.widthEval]
    let xs:=cons (eval4 (mapRankPR p) n (pack w) (pack z) c)
      (cons n (cons (pack w) (cons (pack z) (cons c Fin.elim0))))
    have h₀ : (PR.proj 0:PR 5).eval xs=eval4 (mapRankPR p) n (pack w) (pack z) c:=rfl
    have h₁ : (PR.proj 1:PR 5).eval xs=n:=rfl
    have h₂ : (PR.proj 2:PR 5).eval xs=pack w:=rfl
    have h₃ : (PR.proj 3:PR 5).eval xs=pack z:=rfl
    have h₄ : (PR.proj 4:PR 5).eval xs=c:=rfl
    rw [h₀,h₁,h₂,h₃,h₄];simp only [unpack_pack,runInc,tupleLookupExact]
    rw [rankCountPRExact,rankCountPRExact]
    change encode (pairRank p w z ((w[w.length-(n+1)]?).getD 0) c)
      (eval4 (mapRankPR p) n (pack w) (pack z) c)+1=_
    rw [ih (by omega)]
    have hlt : w.length-(n+1)<w.length:=by omega
    have eq : w.length-(n+1)+1=w.length-n:=by omega
    rw [List.drop_eq_getElem_cons hlt,List.getElem?_eq_getElem hlt,List.map_cons,pack,eq]
    rfl

theorem mapRankFullExact (p : PR 3) (w z : List Nat) (c : Nat) :
    eval4 (mapRankPR p) w.length (pack w) (pack z) c=
      pack (w.map (fun x=>occurrenceRank (fun a b=>eval3 p a b c=1) (w++z) x)) := by
  rw [mapRankPRExact _ _ _ _ _ (Nat.le_refl _),Nat.sub_self,List.drop_zero]
  congr 1
  apply List.map_congr_left
  intro a _
  exact pairRankExact _ _ _ _ _

#print axioms rankCountPRExact
#print axioms occurrenceRankReflect
#print axioms mapRankFullExact
end NativeLongAsk.OrderSemantic.OpenAggregate
