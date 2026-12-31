import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.MasterRowHost
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false
open scoped Classical
namespace FiniteOrderAnalysis.HenkinRelativeWordOrder.NumericInterpretation.Host
open Aperture.Bridge Aperture.Code Aperture.Batch Aperture.PRA
open OrdinalAnalysis FiniteTrace.ClockNative
open ClassicalBuchholz.DecoratedWordNumeric.Host
attribute [local irreducible] admitted before
variable (K : Codes) (G : Grammar K)

def outerF (N : Nat) : OrderFunctor.{0} := OrderFunctor.indexedSum (RelationalOrder.finite (N+1)) (fun d=>rowF d.down.val)
def outerD (N : Nat) : Capability.Operator.DilatorSpec (outerF N) :=
  Capability.Operator.DilatorSpec.indexedSum (finite_wf (N+1)) (fun d=>rowD d.down.val)
abbrev OuterLabel (N : Nat) := ((outerF N).obj (A1 K G)).Carrier

def outerEncode (N : Nat) (w : OuterLabel K G N) : Nat :=
  blockCode N w.1.down (rowEncode K G w.1.down.val w.2)
theorem outerRow (N : Nat) (d : Fin (N+1)) : Codes.diagonalRow (min d.val N)=Codes.diagonalRow d.val := by
  rw [Nat.min_eq_left (by omega)]

theorem outerValid (N : Nat) (w : OuterLabel K G N) :
    at2 ((Codes.masterBlocks N).valid (rbase K)) 0 (outerEncode K G N w)=1 := by
  rcases w with ⟨i,x⟩
  unfold outerEncode Codes.masterBlocks
  rw [rosterValid,outerRow]
  exact rowValid K G _ x

theorem outerSupport (N : Nat) (w : OuterLabel K G N) (a : Nat) :
    at2 (Codes.masterBlocks N).support a (outerEncode K G N w)=1↔
      ∃ x∈(outerD N).support.support (A1 K G) w,x.val=a := by
  rcases w with ⟨i,x⟩
  unfold outerEncode Codes.masterBlocks
  rw [rosterSupport,outerRow]
  exact rowSupport K G _ x a

theorem outerBefore (N : Nat) (w v : OuterLabel K G N) :
    at3 ((Codes.masterBlocks N).before (rbase K)) 0 (outerEncode K G N w) (outerEncode K G N v)=1↔
    ((outerF N).obj (A1 K G)).lt w v := by
  rcases w with ⟨i,x⟩
  rcases v with ⟨j,y⟩
  let Q : ULift.{0,0} (Fin (N+1))→Nat→Nat→Prop := fun i a b=>at3 ((Codes.diagonalRow i.down.val).before (rbase K)) 0 a b=1
  let en : (i : ULift.{0,0} (Fin (N+1)))→RowLabel K G i.down.val→Nat := fun i=>rowEncode K G i.down.val
  have h := rosterBefore (rbase K) (fun d=>Codes.diagonalRow (min d N)) 0 N i.down j.down (en i x) (en j y)
  rw [outerRow N i.down] at h
  have h1 : (i.down=j.down)↔i=j := ⟨ULift.ext,fun h=>congrArg ULift.down h⟩
  have h2 : (i.down.val<j.down.val∨i.down=j.down∧Q i (en i x) (en j y))↔
      (i.down.val<j.down.val∨i=j∧Q i (en i x) (en j y)) := or_congr Iff.rfl (and_congr h1 Iff.rfl)
  have h3 := @sigmaCodeLex (ULift.{0,0} (Fin (N+1))) (fun i=>RowLabel K G i.down.val)
    (fun i j=>i.down.val<j.down.val) (fun i=>((rowF i.down.val).obj (A1 K G)).lt)
    en Q (fun i=>rowBefore K G i.down.val) i j x y
  exact h.trans (h2.trans h3)

theorem outerSurj (N c : Nat) (hv : at2 ((Codes.masterBlocks N).valid (rbase K)) 0 c=1)
    (hs : ∀ a,at2 (Codes.masterBlocks N).support a c=1→admitted K a) :
    ∃ w : OuterLabel K G N,outerEncode K G N w=c := by
  obtain ⟨i,p,he,hp⟩:=rosterSurj (rbase K) (fun d=>Codes.diagonalRow (min d N)) 0 N c hv
  rw [outerRow] at hp
  obtain ⟨x,hx⟩:=rowSurj K G i.val p hp (fun a ha=>hs a (by
    rw [←he]
    unfold Codes.masterBlocks
    rw [rosterSupport,outerRow]
    exact ha))
  exact ⟨⟨⟨i⟩,x⟩,by change blockCode N i (rowEncode K G i.val x)=c;rw [hx,he]⟩

/-- Associativity of dependent lexicographic index sums. -/
theorem sigmaAssocLex {I : Type} {J : I→Type} {F : (PSigma J)→Type}
    (R : I→I→Prop) (S : ∀ i,J i→J i→Prop) (T : ∀ a,F a→F a→Prop)
    (a b : PSigma F) :
    PSigma.Lex (PSigma.Lex R S) T a b↔
      PSigma.Lex R (fun i=>PSigma.Lex (S i) (fun j=>T ⟨i,j⟩))
        ⟨a.1.1,⟨a.1.2,a.2⟩⟩ ⟨b.1.1,⟨b.1.2,b.2⟩⟩ := by
  rcases a with ⟨⟨i,j⟩,a⟩
  rcases b with ⟨⟨k,l⟩,b⟩
  constructor
  · intro h
    cases h with
    | left _ _ h =>
      cases h with
      | left _ _ h=>exact .left _ _ h
      | right _ h=>exact .right _ (.left _ _ h)
    | right _ h=>exact .right _ (.right _ h)
  · intro h
    cases h with
    | left _ _ h=>exact .left _ _ (.left _ _ h)
    | right _ h=>
      cases h with
      | left _ _ h=>exact .left _ _ (.right _ h)
      | right _ h=>exact .right _ h

abbrev MasterBlockLabel (N : Nat) := (RelationalOrder.indexedSum (diagonalCutoff N)
    (fun i=>((payloadF i.2.down.val (i.1.down.val-i.2.down.val)).obj (A1 K G)))).Carrier

def flattenMasterBlock (N : Nat) (w : MasterBlockLabel K G N) : OuterLabel K G N :=
  ⟨w.1.1,⟨w.1.2,w.2⟩⟩

def unflattenMasterBlock (N : Nat) (w : OuterLabel K G N) : MasterBlockLabel K G N :=
  ⟨⟨w.1,w.2.1⟩,w.2.2⟩

theorem flattenMasterOrder (N : Nat) (w v : MasterBlockLabel K G N) :
    ((outerF N).obj (A1 K G)).lt (flattenMasterBlock K G N w) (flattenMasterBlock K G N v)↔
    (RelationalOrder.indexedSum (diagonalCutoff N) (fun i=>((payloadF i.2.down.val (i.1.down.val-i.2.down.val)).obj (A1 K G)))).lt w v :=
  (sigmaAssocLex (RelationalOrder.finite (N+1)).lt (fun i=>(RelationalOrder.finite (i.down.val+1)).lt)
    (fun i=>((payloadF i.2.down.val (i.1.down.val-i.2.down.val)).obj (A1 K G)).lt) w v).symm

#print axioms outerBefore
#print axioms outerSurj
#print axioms flattenMasterOrder
end FiniteOrderAnalysis.HenkinRelativeWordOrder.NumericInterpretation.Host

