import NativeCompileLocalStair
import NativeIntrinsicStairQuotient
namespace NativeFiniteActorLD
open NativeLazyReceipt NativeLazyReceipt.Semantic
noncomputable section
open Classical
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000

theorem specialStrictGreatest {M : Carrier} (G : Good M) (r : NTerm) (hi : ¬M (Marker r)) (hr : M r)
    (q : Paired (Lift M (Marker r))) (ne : q≠specialPair G r hi hr) :
    lowerRank (G.lift hi hr) q (specialPair G r hi hr) := by
  let s:=specialPair G r hi hr
  have sa:active s:=special_member G.leaf
  refine ⟨sa,?_⟩
  by_cases aq:active q
  · apply Or.inr
    have reg:actorRoot q.val≠Marker r:=fun eq=>ne (Subtype.ext (by
      rcases q with ⟨⟨a,b⟩,h⟩
      change NTerm.pair a b=NTerm.pair r .leaf at eq
      exact Prod.ext (NTerm.pair.inj eq).1 (NTerm.pair.inj eq).2))
    have out:=outputRegular G r hi hr s q sa
    apply (activeRegular r (act (G.lift hi hr) s q) out).mpr
    rw [projAct G r hi hr]
    have ina := projSpecialInactive G r hi hr s rfl
    rw [inactiveAct G _ _ ina]
    exact (activeRegular r q reg).mp aq
  · exact Or.inl aq

/-- Greatest root property in the actual actor product relation,
    independent of LocalStair or any supplied rank. -/
def RootGreatest {M : Carrier} (G : Good M) (q : Actor) :=
  ∀ (hq1 : M q.1) (hq2 : M q.2) (p : Paired M),
    p.val=q∨lowerRank G p ⟨q,hq1,hq2⟩

theorem safeRootGreatest {M : Carrier} (G : Good M) (r : NTerm) (hi : ¬M (Marker r)) (hr : M r) :
    RootGreatest (G.lift hi hr) (r,.leaf) := by
  intro h1 h2 p
  by_cases e:p.val=(r,.leaf)
  · exact Or.inl e
  · exact Or.inr (specialStrictGreatest G r hi hr p (fun ep=>e (congrArg Subtype.val ep)))

theorem rootGreatestTransport {M N : Carrier} (e:M=N) (G : Good M) (H : Good N) (q : Actor) (h : RootGreatest G q) :
    RootGreatest H q := by subst N;exact h

theorem compileStopGreatest {S : Type} (G : SourceGraph S) (q : S) (B : PlainBoard) (h : G.active q=false) :
    RootGreatest (compile_stop G q B h).board.good (compile_stop G q B h).board.desc.rootActor :=
  safeRootGreatest B.good B.reserve B.reserved.2.1 B.reserved.1

theorem compileStepGreatest {S : Type} (G : SourceGraph S) (q : S) (B : PlainBoard)
    (act : G.active q=true) (rec : ∀ t,G.edge t q→∀ B,CompileResult G t B) :
    RootGreatest (compile_step G q B act rec).board.good (compile_step G q B act rec).board.desc.rootActor := by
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
  let D := Desc.lift (.union ds) frozen
  have semEq : D.sem = Lift (Union Ms) (.pair frozen .leaf) := by
    change (Desc.lift (.union ds) frozen).sem = _
    rw [compile_lift_sem,compile_union_sem ds ts chain sm growth]
  have GL := safeRootGreatest Gun frozen frozenRes.2.1 frozenRes.1
  change RootGreatest (M:=D.sem) (compile_step G q B act rec).board.good (frozen,.leaf)
  exact rootGreatestTransport semEq.symm _ _ _ GL

theorem compileRootGreatest {S : Type} (G : SourceGraph S) (q : S) (B : PlainBoard) :
    RootGreatest (Compile.compute G q B).board.good (Compile.compute G q B).board.desc.rootActor := by
  have eq : Compile.compute G q B =
    compileBody G q (fun t _ B=>Compile.compute G t B) B := by
    unfold Compile.compute
    rw [WellFounded.fix_eq]
  by_cases h:G.active q=true
  · have e : Compile.compute G q B=compile_step G q B h (fun t _ B=>Compile.compute G t B) :=
      eq.trans (by unfold compileBody;rw [dite_eq_left h])
    exact e.symm ▸ compileStepGreatest G q B h _
  · have hfalse:G.active q=false:=by cases e:G.active q <;> simp_all
    have e : Compile.compute G q B=compile_stop G q B hfalse :=
      eq.trans (by unfold compileBody;rw [dite_eq_right h])
    exact e.symm ▸ compileStopGreatest G q B hfalse

def compileRootPair {S : Type} (G : SourceGraph S) (q : S) (B : PlainBoard) :=
  let R:=Compile.compute G q B
  (⟨R.board.desc.rootActor,R.board.good.down _ _ R.topActive⟩ : Paired R.board.desc.sem)

theorem compileGreatestRank {S : Type} (G : SourceGraph S) (q : S) (B : PlainBoard) (h : LocalStair B.good)
    (c : RankClass (Compile.compute G q B).board.good (compileLocalStair G q B h)) :
    classLt _ _ c (rankMk _ _ (compileRootPair G q B))∨c=rankMk _ _ (compileRootPair G q B) := by
  let R:=Compile.compute G q B
  let p:=compileRootPair G q B
  obtain ⟨a,rfl⟩:=Quotient.exists_rep c
  rcases compileRootGreatest G q B p.property.1 p.property.2 a with e|lt
  · exact Or.inr (congrArg (rankMk R.board.good (compileLocalStair G q B h)) (Subtype.ext e))
  · exact Or.inl lt

#print axioms safeRootGreatest
#print axioms compileRootGreatest
#print axioms compileGreatestRank
end
end NativeFiniteActorLD
