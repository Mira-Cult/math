import NumericTraceRanks

/-! For increasing support tuples only cross comparisons are needed:
the argument's index already counts all smaller arguments in its
own list. This matters for a pair-of-trees course table, where
two children of the same parent need not be an earlier pair. -/
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option linter.unusedSimpArgs false
namespace NativeLongAsk.OrderSemantic.OpenAggregate
open NativeLongAsk OrdinalAnalysis
open NativeLongAsk.ReceiptProofPlan.Numeric
open TraversalPositionHost TraversalPosition TraversalPathHost TraversalPath
open Aperture.Bridge Aperture.Code Aperture.Batch Aperture.KB Aperture.MarkerAddress

def crossRank (p : PR 3) (w z : List Nat) (i c : Nat) : Nat :=
  i+rankCount p z ((w[i]?).getD 0) c z.length

def crossRankStep (p : PR 3) : PR 5 :=
  let w : PR 5 := .proj 2
  let z : PR 5 := .proj 3
  let c : PR 5 := .proj 4
  let i := sub (width w) (inc (.proj 1))
  let x := two tupleLookup i w
  let r := add i (PR.comp (rankCountPR p) (Fin.cases (width z) (Fin.cases z (Fin.cases x (Fin.cases c Fin.elim0)))))
  inc (pair r (.proj 0))

def crossRankPR (p : PR 3) : PR 4 := .recN .zero (crossRankStep p)

theorem crossRankPRExact (p : PR 3) (w z : List Nat) (c n : Nat) (hn : n≤w.length) :
    eval4 (crossRankPR p) n (pack w) (pack z) c=
      pack ((List.range' (w.length-n) n).map (fun i=>crossRank p w z i c)) := by
  induction n with
  | zero=>rfl
  | succ n ih=>
    change (crossRankStep p).eval
      (cons (eval4 (crossRankPR p) n (pack w) (pack z) c)
        (cons n (cons (pack w) (cons (pack z) (cons c Fin.elim0)))))=_
    unfold crossRankStep
    simp only [runInc,runPair,runAdd,eval4Comp,runTwo,runSub,TraversalPositionHost.widthEval]
    let xs:=cons (eval4 (crossRankPR p) n (pack w) (pack z) c)
      (cons n (cons (pack w) (cons (pack z) (cons c Fin.elim0))))
    have h₀ : (PR.proj 0:PR 5).eval xs=eval4 (crossRankPR p) n (pack w) (pack z) c:=rfl
    have h₁ : (PR.proj 1:PR 5).eval xs=n:=rfl
    have h₂ : (PR.proj 2:PR 5).eval xs=pack w:=rfl
    have h₃ : (PR.proj 3:PR 5).eval xs=pack z:=rfl
    have h₄ : (PR.proj 4:PR 5).eval xs=c:=rfl
    rw [h₀,h₁,h₂,h₃,h₄]
    simp only [unpack_pack,runInc,tupleLookupExact]
    rw [rankCountPRExact]
    change encode (crossRank p w z (w.length-(n+1)) c)
      (eval4 (crossRankPR p) n (pack w) (pack z) c)+1=_
    rw [ih (by omega)]
    have eq : w.length-(n+1)+1=w.length-n:=by omega
    change _=pack ((crossRank p w z (w.length-(n+1)) c) ::
      (List.range' (w.length-(n+1)+1) n).map (fun i=>crossRank p w z i c))
    rw [eq,pack]

theorem crossRankFullExact (p : PR 3) (w z : List Nat) (c : Nat) :
    eval4 (crossRankPR p) w.length (pack w) (pack z) c=
      pack ((List.range w.length).map (fun i=>crossRank p w z i c)) := by
  rw [crossRankPRExact _ _ _ _ _ (Nat.le_refl _),Nat.sub_self,←List.range_eq_range']

/-- The own-list rank is exactly the index in a strictly increasing
list whose comparison is irreflexive and transitive. -/
theorem occurrenceRankAt (R : Nat→Nat→Prop) [DecidableRel R] (w : List Nat)
    (irr : ∀ x,¬R x x) (trans : ∀ {x y z},R x y→R y z→R x z)
    (inc : w.Pairwise R) (i : Nat) (hi : i<w.length) :
    occurrenceRank R w w[i]=i := by
  induction w generalizing i with
  | nil=>simp at hi
  | cons a w ih=>
    rw [List.pairwise_cons] at inc
    cases i with
    | zero=>
      have h : (w.filter (fun y=>decide (R y a)))=[] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro y hy
        obtain ⟨hy,hr⟩:=List.mem_filter.mp hy
        exact irr a (trans (inc.1 y hy) (of_decide_eq_true hr))
      simp [occurrenceRank,irr,h]
    | succ i=>
      have hi' : i<w.length:=by simpa using hi
      have ha:=inc.1 w[i] (List.getElem_mem hi')
      have e:=ih inc.2 i hi'
      simp [occurrenceRank,ha] at *
      omega

theorem crossRankAsOccurrence (p : PR 3) (w z : List Nat) (c i : Nat)
    (hi : i<w.length)
    (irr : ∀ x,eval3 p x x c≠1)
    (trans : ∀ {x y t},eval3 p x y c=1→eval3 p y t c=1→eval3 p x t c=1)
    (inc : w.Pairwise (fun a b=>eval3 p a b c=1)) :
    crossRank p w z i c=occurrenceRank (fun a b=>eval3 p a b c=1) (w++z) w[i] := by
  unfold crossRank
  rw [rankCountFilter _ _ _ _ _ (Nat.le_refl _),List.take_length,List.getElem?_eq_getElem hi]
  have e:=occurrenceRankAt (fun a b=>eval3 p a b c=1) w irr trans inc i hi
  simp only [Option.getD_some]
  calc
    i+occurrenceRank (fun a b=>eval3 p a b c=1) z w[i] =
      occurrenceRank (fun a b=>eval3 p a b c=1) w w[i] +
        occurrenceRank (fun a b=>eval3 p a b c=1) z w[i] :=
          congrArg (fun n=>n+occurrenceRank (fun a b=>eval3 p a b c=1) z w[i]) e.symm
    _ = _ := by simp [occurrenceRank]

#print axioms crossRankFullExact
#print axioms crossRankAsOccurrence
end NativeLongAsk.OrderSemantic.OpenAggregate
