import NativeLocalStair
namespace NativeFiniteActorLD
open NativeLazyReceipt NativeLazyReceipt.Semantic
noncomputable section
open Classical
set_option maxHeartbeats 1600000
set_option maxRecDepth 100000

theorem localStairTransport {M N : Carrier} (e : M=N) (G : Good M) (H : Good N) (P : LocalStair G) : LocalStair H := by
  subst N
  exact P

theorem compileStopStair {S : Type} (G : SourceGraph S) (q : S) (B : PlainBoard)
    (h : G.active q=false) (P : LocalStair B.good) : LocalStair (compile_stop G q B h).board.good :=
  localStairLift B.good P B.reserve B.reserved.2.1 B.reserved.1

theorem compileStepStair {S : Type} (G : SourceGraph S) (q : S) (B : PlainBoard)
    (act : G.active q=true)
    (rec : ∀ t,G.edge t q→∀ B,CompileResult G t B)
    (preserve : ∀ t (h : G.edge t q) (B : PlainBoard),LocalStair B.good→LocalStair (rec t h B).board.good)
    (P : LocalStair B.good) : LocalStair (compile_step G q B act rec).board.good := by
  let run : Nat → PlainBoard := Nat.rec B (fun i b => (rec (G.next q i) (G.step q act i) b).board)
  let returns (i : Nat) : CompileResult G (G.next q i) (run i) :=
    rec (G.next q i) (G.step q act i) (run i)
  have next (i : Nat) : run (i+1)=(returns i).board := rfl
  let ds : Nat→Desc := fun i => (run i).desc
  let Ms : Nat→Carrier := fun i => (run i).desc.sem
  let ts : Nat→NTerm := fun i => (run i).reserve
  let ss : Nat→NTerm := fun i => (returns i).spareReserve
  have game : GameChain Ms := fun i => by
    change GameExtension (run i).desc.sem (run (i+1)).desc.sem
    rw [next i]
    exact (returns i).extension
  have chain : Chain Ms := fun i => (game i).1
  have Gs : ∀ i, Good (Ms i) := fun i => (run i).good
  have Ps : ∀ i, LocalStair (Gs i) := by
    intro i
    induction i with
    | zero=>exact P
    | succ i ih=>exact preserve _ (G.step q act i) (run i) ih
  have sm : ∀ i, SmallStable (Ms i) (Ms (i+1)) (ts i) := fun i => by
    change SmallStable (run i).desc.sem (run (i+1)).desc.sem (run i).reserve
    rw [next i]
    exact (returns i).small
  have growth : ∀ i, leaves (ts i) < leaves (ts (i+1)) := fun i => by
    change leaves (run i).reserve < leaves (run (i+1)).reserve
    rw [next i]
    exact Nat.lt_trans (returns i).growth.1 (returns i).growth.2
  let frozen := ss 0
  have fRes1 : Reserve (Ms 1) frozen := (returns 0).spare_reserved
  have fslt : leaves frozen < leaves (ts 1) := (returns 0).growth.2
  have fstsmall := direct_union_small chain sm growth 1
  have frozenRes : Reserve (Union Ms) frozen :=
    ⟨⟨1,fRes1.1⟩,fun h => fRes1.2.1
      ((fstsmall (.pair frozen .leaf) (by simp [leaves]; omega)).mp h),fRes1.2.2⟩
  have Gun := Good.union_rank_free game Gs
  have Pun := localStairUnion game Gs Ps
  let D := Desc.lift (.union ds) frozen
  have semEq : D.sem = Lift (Union Ms) (.pair frozen .leaf) := by
    change (Desc.lift (.union ds) frozen).sem = _
    rw [compile_lift_sem,compile_union_sem ds ts chain sm growth]
  have PL := localStairLift Gun Pun frozen frozenRes.2.1 frozenRes.1
  change LocalStair (M:=D.sem) (compile_step G q B act rec).board.good
  exact localStairTransport semEq.symm _ _ PL

theorem compileLocalStair {S : Type} (G : SourceGraph S) (q : S) :
    ∀ B : PlainBoard, LocalStair B.good→LocalStair (Compile.compute G q B).board.good := by
  induction q using G.wf.induction with
  | h q ih=>
    intro B P
    have eq : Compile.compute G q B =
      compileBody G q (fun t _ B=>Compile.compute G t B) B := by
      unfold Compile.compute
      rw [WellFounded.fix_eq]
    by_cases h:G.active q=true
    · have e : Compile.compute G q B=compile_step G q B h (fun t _ B=>Compile.compute G t B) :=
        eq.trans (by unfold compileBody;rw [dite_eq_left h])
      exact e.symm ▸ compileStepStair G q B h _ (fun t ht b hst=>ih t ht b hst) P
    · have hfalse:G.active q=false:=by cases e:G.active q <;> simp_all
      have e : Compile.compute G q B=compile_stop G q B hfalse :=
        eq.trans (by unfold compileBody;rw [dite_eq_right h])
      exact e.symm ▸ compileStopStair G q B hfalse P

theorem compileSeedStair : LocalStair CompileCanary.seed.good := by
  have e : CompileCanary.seed.desc.sem=Lift NativeLazyReceipt.Semantic.Polynomial.Base (.pair .leaf .leaf) := by
    change (Desc.lift .base .leaf).sem=_
    rw [compile_lift_sem]
    congr
    funext t;apply propext
    simp [Desc.sem,Desc.member,NativeLazyReceipt.Semantic.Polynomial.Base]
  exact localStairTransport e.symm _ _ (localStairLift NativeLazyReceipt.Semantic.Polynomial.baseGood localStairBase .leaf (by intro h;cases h) rfl)

theorem allCompiledStair {S : Type} (G : SourceGraph S) (q : S) :
    LocalStair (Compile.compute G q CompileCanary.seed).board.good := compileLocalStair G q _ compileSeedStair

#print axioms compileLocalStair
#print axioms allCompiledStair
end
end NativeFiniteActorLD
