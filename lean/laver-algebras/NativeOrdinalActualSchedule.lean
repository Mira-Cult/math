import NativeOrdinalFairSum
import NativeIntrinsicClassGeometry
universe u

namespace NativeOrdinalActualSchedule
open NativeOrdinalFairSum NativeLazyReceipt NativeLazyReceipt.Semantic NativeFiniteActorLD
set_option maxHeartbeats 1800000
set_option maxRecDepth 100000
noncomputable section
variable {A : Type u} (O : OrdinalOps A)
def scheduled {S : Type} (G : SourceGraph S) (rank : S→A) (q : S) (i : Nat) :=
  rank (G.next q i)
theorem actualFair {S : Type} (G : SourceGraph S) (rank : S→A) (q : S) (a:G.active q=true) :
    ∀ i start,∃ j,start≤j∧scheduled G rank q j=scheduled G rank q i := by
  intro i start
  obtain ⟨j,lo,e⟩:=G.fair q (G.next q i) (G.step q a i) start
  exact ⟨j,lo,congrArg rank e⟩
theorem allChildUpper {S : Type} (G : SourceGraph S) (rank : S→A) (q : S)
    (_a:G.active q=true) (p : S) (e:G.edge p q) :
    O.le (O.succ (rank p)) (sourceRank O (scheduled G rank q)) := by
  obtain ⟨i,_,eq⟩:=G.fair q p e 0
  have h:=O.supUpper (fun j=>O.succ (scheduled G rank q j)) i
  simpa [scheduled,eq,sourceRank] using h
theorem allChildLeast {S : Type} (G : SourceGraph S) (rank : S→A) (q : S)
    (a:G.active q=true) (b : A) (upper : ∀ p,G.edge p q→O.le (O.succ (rank p)) b) :
    O.le (sourceRank O (scheduled G rank q)) b :=
  O.supLeast (fun i=>upper _ (G.step q a i))
theorem actualGreatestStageType {S : Type} (G : SourceGraph S) (rank : S→A) (q : S)
    (a:G.active q=true) (seed : A) :
    O.sup (fun i=>O.succ (stage O seed (fun j=>O.pow (scheduled G rank q j)) i))=
    O.add seed (O.pow (sourceRank O (scheduled G rank q))) :=
  greatestSeedTypeSup O seed _ (actualFair G rank q a)
theorem actualArbitraryStageType {S : Type} (G : SourceGraph S) (rank : S→A) (q : S)
    (a:G.active q=true) (seed : A) (v : Nat→A)
    (shape : ∀ i,v i=O.pow (scheduled G rank q i)∨v i=O.add (O.pow (scheduled G rank q i)) (O.pow O.zero)) :
    O.sup (stage O seed v)=O.add seed (O.pow (sourceRank O (scheduled G rank q))) :=
  arbitrarySeedStageSup O seed _ v (actualFair G rank q a) shape

/-- The sole unmet library instantiation is a standard ordinal-valued
    order-type operator on the already verified intrinsic class orders.
    Its two equations are precisely the kernel-checked class geometry:
    liftClassSuccessor and unionClassSup, not a compilation-rank premise. -/
structure ChartTypeValuation (O : OrdinalOps A) where
  value : {M : Carrier} → (G : Good M) → LocalStair G → A
  liftLaw : ∀ {M : Carrier} (G : Good M) (P : LocalStair G) (r : NTerm)
    (hi : ¬M (Marker r)) (hr : M r),
    value (G.lift hi hr) (localStairLift G P r hi hr)=O.succ (value G P)
  unionLaw : ∀ {M : Nat→Carrier} (C : GameChain M) (Gs : ∀ i,Good (M i))
    (Ps : ∀ i,LocalStair (Gs i)),
    value (Good.union_rank_free C Gs) (localStairUnion C Gs Ps)=O.sup (fun i=>value (Gs i) (Ps i))
variable (V : ChartTypeValuation O)
def boardType {O' : OrdinalOps A} (V' : ChartTypeValuation O') (B : PlainBoard) (P : LocalStair B.good) : A := V'.value B.good P
theorem boardTypeCongr {B C : PlainBoard} (e:B=C) (P:LocalStair B.good) (Q:LocalStair C.good) :
    boardType V B P=boardType V C Q := by subst C;rfl
def increment {S : Type} (G : SourceGraph S) (rank : S→A) (q : S) : A :=
  if G.active q then O.add (O.pow (rank q)) (O.pow O.zero) else O.pow O.zero
def RootRankSpec {S : Type} (G : SourceGraph S) (rank : S→A) : Prop :=
  (∀ q,G.active q=false→rank q=O.zero) ∧
  (∀ q,G.active q=true→rank q=sourceRank O (scheduled G rank q))

theorem compileTypeStop {S : Type} (G : SourceGraph S) (q : S) (B : PlainBoard)
    (h : G.active q=false) (P : LocalStair B.good) :
    boardType V (compile_stop G q B h).board (compileStopStair G q B h P)=O.succ (boardType V B P) :=
  V.liftLaw B.good P B.reserve B.reserved.2.1 B.reserved.1

theorem compileTypeStep {S : Type} (G : SourceGraph S) (rank : S→A) (q : S) (B : PlainBoard)
    (act : G.active q=true) (spec : RootRankSpec O G rank)
    (rec : ∀ t,G.edge t q→∀ B,CompileResult G t B)
    (preserve : ∀ t (h : G.edge t q) (B : PlainBoard),LocalStair B.good→LocalStair (rec t h B).board.good)
    (typeChild : ∀ t (ht : G.edge t q) (B : PlainBoard) (P : LocalStair B.good),
      boardType V (rec t ht B).board (preserve t ht B P)=
      O.add (boardType V B P) (increment O G rank t))
    (P : LocalStair B.good) :
    boardType V (compile_step G q B act rec).board (compileStepStair G q B act rec preserve P)=
      O.succ (O.add (boardType V B P) (O.pow (rank q))) := by
  let run : Nat → PlainBoard := Nat.rec B (fun i b => (rec (G.next q i) (G.step q act i) b).board)
  let returns (i : Nat) : CompileResult G (G.next q i) (run i) := rec (G.next q i) (G.step q act i) (run i)
  have next (i : Nat) : run (i+1)=(returns i).board := rfl
  let ds : Nat→Desc := fun i => (run i).desc
  let Ms : Nat→Carrier := fun i => (run i).desc.sem
  let ts : Nat→NTerm := fun i => (run i).reserve
  let ss : Nat→NTerm := fun i => (returns i).spareReserve
  have game : GameChain Ms := fun i => by
    change GameExtension (run i).desc.sem (run (i+1)).desc.sem
    rw [next i];exact (returns i).extension
  have chain : Chain Ms := fun i => (game i).1
  have Gs : ∀ i, Good (Ms i) := fun i => (run i).good
  have Ps : ∀ i, LocalStair (Gs i) := by
    intro i
    induction i with
    | zero=>exact P
    | succ i ih=>exact preserve _ (G.step q act i) (run i) ih
  let v:=fun i=>increment O G rank (G.next q i)
  have recType (i : Nat) : boardType V (run i) (Ps i)=stage O (boardType V B P) v i := by
    induction i with
    | zero=>rfl
    | succ i ih=>
      have h:=typeChild (G.next q i) (G.step q act i) (run i) (Ps i)
      change boardType V (run (i+1)) (Ps (i+1))=O.add (stage O (boardType V B P) v i) (v i)
      exact h.trans (congrArg (fun a=>O.add a (v i)) ih)
  have shape (i : Nat) : v i=O.pow (scheduled G rank q i)∨
      v i=O.add (O.pow (scheduled G rank q i)) (O.pow O.zero) := by
    unfold v increment scheduled
    cases e:G.active (G.next q i)
    · left;rw [spec.1 _ e];rfl
    · right;rfl
  have us : V.value (Good.union_rank_free game Gs) (localStairUnion game Gs Ps)=
      O.add (boardType V B P) (O.pow (rank q)) := by
    rw [V.unionLaw game Gs Ps]
    have eq : (fun i=>V.value (Gs i) (Ps i))=stage O (boardType V B P) v := funext recType
    rw [eq,actualArbitraryStageType O G rank q act _ v shape,←spec.2 q act]
  have sm : ∀ i, SmallStable (Ms i) (Ms (i+1)) (ts i) := fun i => by
    change SmallStable (run i).desc.sem (run (i+1)).desc.sem (run i).reserve
    rw [next i];exact (returns i).small
  have growth : ∀ i, leaves (ts i) < leaves (ts (i+1)) := fun i => by
    change leaves (run i).reserve < leaves (run (i+1)).reserve
    rw [next i];exact Nat.lt_trans (returns i).growth.1 (returns i).growth.2
  let frozen := ss 0
  have fRes1 : Reserve (Ms 1) frozen := (returns 0).spare_reserved
  have fslt : leaves frozen < leaves (ts 1) := (returns 0).growth.2
  have fstsmall := direct_union_small chain sm growth 1
  have frozenRes : Reserve (Union Ms) frozen :=
    ⟨⟨1,fRes1.1⟩,fun h => fRes1.2.1 ((fstsmall (.pair frozen .leaf) (by simp [leaves]; omega)).mp h),fRes1.2.2⟩
  have Gun := Good.union_rank_free game Gs
  let D := Desc.lift (.union ds) frozen
  have semEq : D.sem = Lift (Union Ms) (.pair frozen .leaf) := by
    change (Desc.lift (.union ds) frozen).sem = _
    rw [compile_lift_sem,compile_union_sem ds ts chain sm growth]
  have hl:=V.liftLaw Gun (localStairUnion game Gs Ps) frozen frozenRes.2.1 frozenRes.1
  have tr {M N : Carrier} (e:M=N) (G : Good M) (H : Good N) (P : LocalStair G) (Q : LocalStair H) :
      V.value G P=V.value H Q := by subst N;rfl
  have htr:=tr semEq (compile_step G q B act rec).board.good
    (Gun.lift frozenRes.2.1 frozenRes.1) (compileStepStair G q B act rec preserve P)
    (localStairLift Gun (localStairUnion game Gs Ps) frozen frozenRes.2.1 frozenRes.1)
  exact htr.trans (hl.trans (congrArg O.succ us))

theorem actualCompileTypeIncrement {S : Type} (G : SourceGraph S) (rank : S→A)
    (spec : RootRankSpec O G rank) (q : S) :
    ∀ (B : PlainBoard) (P : LocalStair B.good),
      boardType V (Compile.compute G q B).board (compileLocalStair G q B P)=
      O.add (boardType V B P) (increment O G rank q) := by
  induction q using G.wf.induction with
  | h q ih=>
    intro B P
    have eq : Compile.compute G q B=compileBody G q (fun t _ B=>Compile.compute G t B) B := by
      unfold Compile.compute;rw [WellFounded.fix_eq]
    by_cases a:G.active q=true
    · have e : Compile.compute G q B=compile_step G q B a (fun t _ B=>Compile.compute G t B) := by
        rw [eq];unfold compileBody;rw [dite_eq_left a]
      have h:=compileTypeStep O V G rank q B a spec _ (fun t _ b p=>compileLocalStair G t b p)
        (fun t ht b p=>ih t ht b p) P
      have out : boardType V (Compile.compute G q B).board (compileLocalStair G q B P)=
          O.succ (O.add (boardType V B P) (O.pow (rank q))) := by
        exact (boardTypeCongr O V (congrArg CompileResult.board e) _ _).trans h
      rw [out,increment,a]
      change O.succ (O.add (boardType V B P) (O.pow (rank q)))=O.add (boardType V B P) (O.add (O.pow (rank q)) (O.pow O.zero))
      rw [O.powZero,←O.addAssoc,O.addOne]
    · have f:G.active q=false:=by cases e:G.active q <;> simp_all
      have e : Compile.compute G q B=compile_stop G q B f := by
        rw [eq];unfold compileBody;rw [dite_eq_right a]
      have out : boardType V (Compile.compute G q B).board (compileLocalStair G q B P)=O.succ (boardType V B P) :=
        (boardTypeCongr O V (congrArg CompileResult.board e) _ _).trans (compileTypeStop O V G q B f P)
      rw [out,increment,f]
      simp [O.powZero,O.addOne]
theorem actualCompileType {S : Type} (G : SourceGraph S) (rank : S→A)
    (spec : RootRankSpec O G rank) (q : S) (B : PlainBoard) (P : LocalStair B.good) :
    boardType V (Compile.compute G q B).board (compileLocalStair G q B P)=
      O.succ (if G.active q then O.add (boardType V B P) (O.pow (rank q)) else boardType V B P) := by
  rw [actualCompileTypeIncrement O V G rank spec q B P,increment]
  split
  · rw [O.powZero,←O.addAssoc,O.addOne]
  · rw [O.powZero,O.addOne]
/-- If the initial chart has greatest rank gamma, its order type is
    gamma+1. The sole extra ordinary ordinal law used to simplify the
    active formula is 1+ω^rho=ω^rho for positive rho. -/
theorem actualCompileGreatestType {S : Type} (G : SourceGraph S) (rank : S→A)
    (spec : RootRankSpec O G rank) (q : S) (B : PlainBoard) (P : LocalStair B.good)
    (gamma : A) (seed : boardType V B P=O.succ gamma)
    (absorb : ∀ rho,O.lt O.zero rho→O.add (O.pow O.zero) (O.pow rho)=O.pow rho) :
    boardType V (Compile.compute G q B).board (compileLocalStair G q B P)=
      O.succ (O.add gamma (O.pow (rank q))) := by
  rw [actualCompileType O V G rank spec q B P,seed]
  cases e:G.active q
  · change O.succ (O.succ gamma)=O.succ (O.add gamma (O.pow (rank q)))
    rw [spec.1 q e,terminalGreatestSeed O]
  · have pos:O.lt O.zero (rank q):=by rw [spec.2 q e];exact sourcePositive O _
    change O.succ (O.add (O.succ gamma) (O.pow (rank q)))=_
    rw [←terminalGreatestSeed O gamma,O.addAssoc,absorb (rank q) pos]
#print axioms allChildUpper
#print axioms actualGreatestStageType
#print axioms actualCompileType
#print axioms actualCompileGreatestType
end
end NativeOrdinalActualSchedule
