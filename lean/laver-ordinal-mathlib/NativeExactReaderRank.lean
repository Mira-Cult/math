import NativeExactGradeCalibration

namespace NativeLongAsk.HistoricalQuietGraph
open NativeCalibration NativeConcreteOrdinal NativeLazyReceipt.Semantic
open NativeLazyReceipt NativeLongAsk.QuietGraph
open NativeQuery.NativeProofReaderRuntime NativeQuery.NativeChronologicalOracle
open NativeQuery.NativeChronologicalRuntime (Failure PrefixOK)
open NativeQuery.NativeSelectedSemantics NativeQuery.NativeStreamTrace NativeQuery.NativeTerminalTrace
open Aperture.Levels Aperture.Bridge Aperture.KB
open Ordinal
open scoped Ordinal
noncomputable section

/-- Conversely to observedGood, if all comparisons of the actual
chronological reply list succeed, its accumulated bad bit is false. -/
theorem observedAllGood {rel : Nat→Nat→Prop} [DecidableRel rel] {start : State}
    {xs last bad q} (h : ObservedTrace actualObserver rel start xs last bad q)
    (r : Nat→Nat) (hr : Agree r xs)
    (good : ∀ j, j+1<xs.length → rel (r (j+1)) (r j)) : bad=false := by
  induction h with
  | root => rfl
  | reply h a n ih =>
    rename_i xs last bad q
    obtain ⟨hxs,hn⟩ := agreeAppend hr
    have hg : ∀ j, j+1<xs.length → rel (r (j+1)) (r j) := by
      intro j hj; exact good j (by simp; omega)
    have hb := ih hxs hg
    rw [hb]
    cases e : last with
    | none => rfl
    | some x =>
      have hlast := observedLast h
      rw [e] at hlast
      have hne : xs ≠ [] := by intro en; subst xs; simp at hlast
      have hlen : 0<xs.length := List.length_pos_iff_ne_nil.mpr hne
      have hi : xs.length-1<xs.length := by omega
      have hx : x=r (xs.length-1) := by
        rw [List.getLast?_eq_getElem?,hxs _ hi] at hlast
        exact (Option.some.inj hlast).symm
      have hz := good (xs.length-1) (by simp; omega)
      rw [show xs.length-1+1=xs.length by omega,hn,←hx] at hz
      simp [badReply,hz]

theorem observedBadWitness {rel : Nat→Nat→Prop} [DecidableRel rel] {start : State}
    {xs last bad q} (h : ObservedTrace actualObserver rel start xs last bad q)
    (hb : bad=true) (r : Nat→Nat) (hr : Agree r xs) :
    ∃ j, j+1<xs.length ∧ ¬rel (r (j+1)) (r j) := by
  by_contra! e
  have e' := observedAllGood h r hr e
  rw [hb] at e'
  contradiction

theorem compiledTerminalFailure {k : Nat} (i : Present k) (start : State)
    (ht : Silent (proofReader i.toInput).term start.val) :
    TerminalFailure actualObserver (presentRelation i) start := by
  apply terminalFailureOfRuntime i.code _ start ht
  intro r
  obtain ⟨j,u,hr,hf⟩ := proofReaderFailure i.toInput r
  exact ⟨j,u,hf,u,hr,rfl⟩

/-- Every bad reply prefix has reached an inactive native source state.
The terminal runtime witness stops at its first failed comparison,
and selected chronological runs cannot consume a later reply. -/
theorem compiledBadLeaf {k : Nat} (i : Present k) (start : State)
    (ht : Silent (proofReader i.toInput).term start.val)
    {xs last bad q} (h : ObservedTrace actualObserver (presentRelation i) start xs last bad q)
    (hb : bad=true) : active q=false := by
  cases a : active q
  · rfl
  · let r := listStream (xs++[0])
    have hr := listStreamAgrees (xs++[0])
    have hr0 := (agreeAppend hr).1
    obtain ⟨m,hm,hmBad⟩ := observedBadWitness h hb r hr0
    have hnext := ObservedTrace.reply h a 0
    have hpath := traceTrans (fromSilent (r:=r) (i:=0) ht) (observedRun hnext r hr)
    obtain ⟨j,u,htrace,h2,hprefix,_,hnum⟩ := proofReaderTerminal i.toInput r
    have jle : j≤xs.length := by
      by_contra! e
      exact hmBad (hprefix m (by omega))
    have hle := terminalIndexBound htrace
      (fun o z h=>valueNoStep hnum.value h) _ _ hpath
    simp at hle
    omega

theorem compiledGoodRankUpper {k : Nat} (i : Present k) (start : State)
    (ht : Silent (proofReader i.toInput).term start.val) (x : Nat) :
    ∀ xs q, ObservedTrace actualObserver (presentRelation i) start xs (some x) false q →
    sourceOrdinalRank source q ≤ 1+Ordinal.typein (presentRelation i) x := by
  induction x using (IsWellOrder.wf (r:=presentRelation i)).induction with
  | h x ih =>
    intro xs q h
    have a := noGoodReturn (compiledTerminalFailure i start ht) h
    rw [(sourceOrdinalSpec source).2 q a]
    apply Ordinal.iSup_le
    intro d
    let y := (diagPair d).1
    let p := queryAt q y
    have hr := ObservedTrace.reply h a y
    change sourceOrdinalRank source p+1 ≤ 1+Ordinal.typein (presentRelation i) x
    by_cases hy : presentRelation i y x
    · have hg : ObservedTrace actualObserver (presentRelation i) start (xs++[y]) (some y) false p := by
        simpa [badReply,hy,p,actualObserver] using hr
      have hlow := ih y hy _ _ hg
      have hlt := (Ordinal.typein_lt_typein (r:=presentRelation i)).mpr hy
      calc
        sourceOrdinalRank source p+1 ≤ (1+Ordinal.typein (presentRelation i) y)+1 := add_le_add hlow (le_refl _)
        _ = 1+(Ordinal.typein (presentRelation i) y+1) := add_assoc _ _ _
        _ ≤ 1+Ordinal.typein (presentRelation i) x := add_le_add (le_refl _) (Order.add_one_le_iff.mpr hlt)
    · have hb : ObservedTrace actualObserver (presentRelation i) start (xs++[y]) (some y) true p := by
        simpa [badReply,hy,p,actualObserver] using hr
      have ha := compiledBadLeaf i start ht hb rfl
      rw [(sourceOrdinalSpec source).1 p ha]
      change (0:Ordinal)+1 ≤ 1+Ordinal.typein (presentRelation i) x
      simp

theorem omegaLEPresent {k : Nat} (i : Present k) : ω ≤ Ordinal.type (presentRelation i) := by
  apply le_trans _ (Cardinal.ord_card_le (Ordinal.type (presentRelation i)))
  apply Cardinal.omega0_le_ord.mpr
  rw [Ordinal.card_type,Cardinal.mk_nat]

/-- Exact rank (not just cofinal lower coverage) of the actual
compiled reader's normalized root for every certified numerical
well-order on all of Nat. -/
theorem exactProofReaderSourceRank {k : Nat} (i : Present k) (start : State)
    (ht : Silent (proofReader i.toInput).term start.val) :
    sourceOrdinalRank source start=Ordinal.type (presentRelation i) := by
  have hT := compiledTerminalFailure i start ht
  apply le_antisymm
  · have a := noGoodReturn hT (ObservedTrace.root)
    rw [(sourceOrdinalSpec source).2 start a]
    apply Ordinal.iSup_le
    intro d
    let y := (diagPair d).1
    let p := queryAt start y
    have h : ObservedTrace actualObserver (presentRelation i) start [y] (some y) false p := by
      simpa [badReply,p,actualObserver] using (ObservedTrace.reply (ObservedTrace.root (O:=actualObserver) (r:=presentRelation i) (start:=start)) a y)
    have hup := compiledGoodRankUpper i start ht y _ _ h
    have hlt := Ordinal.typein_lt_type (presentRelation i) y
    change sourceOrdinalRank source p+1 ≤ Ordinal.type (presentRelation i)
    calc
      sourceOrdinalRank source p+1 ≤ (1+Ordinal.typein (presentRelation i) y)+1 := add_le_add hup (le_refl _)
      _ = 1+(Ordinal.typein (presentRelation i) y+1) := add_assoc _ _ _
      _ ≤ 1+Ordinal.type (presentRelation i) := add_le_add (le_refl _) (Order.add_one_le_iff.mpr hlt)
      _ = Ordinal.type (presentRelation i) := Ordinal.one_add_of_omega0_le (omegaLEPresent i)
  · let C := coverageOfTerminalFailure actualObserver (presentRelation i) start hT
    exact sourceCoverageBound source (presentRelation i) C start ⟨[],ObservedTrace.root⟩

open NativeQuery.NativeReaderClosedness NativeQuery.NativeSourceReceiptExact
open NativeLongAsk.FinitePlan.Numeric

theorem exactProofReaderWitness {k : Nat} (i : Present k) :
    ∃ q : State, GradeRoot k q ∧ sourceOrdinalRank source q=Ordinal.type (presentRelation i) := by
  let t := (proofReader i.toInput).term
  have hc := readerClosed i.toInput
  have ha := typedAcc (Aperture.Tier.Native.Ask.Static.twoSorts i.toInput) t CN hc.1 hc.2
  obtain ⟨q,hq⟩ := normalize t ha
  exact ⟨q,⟨t,CN,hc.1,hc.2,silentLiteralTrace hq⟩,exactProofReaderSourceRank i q hq⟩


/-- The same actual compiled chart has the closed algebraic rank
corresponding to the exact infinite source-order rank. -/
theorem exactProofReaderChartRank {k : Nat} (i : Present k) (start : State)
    (ht : Silent (proofReader i.toInput).term start.val) :
    rootRank source start=ω ^ Ordinal.type (presentRelation i) := by
  rw [rootRank,compileConcreteRank,exactProofReaderSourceRank i start ht]
  exact absorbOne (lt_of_lt_of_le omega0_pos (omegaLEPresent i))

#print axioms exactProofReaderChartRank

#print axioms observedAllGood
#print axioms observedBadWitness
#print axioms compiledBadLeaf
#print axioms compiledGoodRankUpper
#print axioms exactProofReaderSourceRank
#print axioms exactProofReaderWitness
end
end NativeLongAsk.HistoricalQuietGraph
