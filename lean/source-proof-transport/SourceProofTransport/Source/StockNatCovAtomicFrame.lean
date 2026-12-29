import SourceProofTransport.Source.StockNatCovNumFrame
import SourceProofTransport.Source.StockFiniteFormulaType

/-! Moving atomic certificates are derived from the exact finite frame
and source terms. No premise mentions prepared arithmetic acceptance. -/
namespace StockNatCovAtomicFrame
open Z3Source RichGentzen RichGentzen.Signed StockGroundTarget
open StockNatMatrixCov StockNatCovAtoms StockNatCovNumFrame StockNatCovInduction
open StockLocalNumberCheck StockShapeWell StockPreparedNatPair
open StockLinkedNumberTotal (memAt numTyped)
open StockNatMemberTotal (memberNeed guardAtHit)
open StockNatMemberProof (lowRoof openPair)
open StockPALeavesSymbolicThree (leftT)
open StockEqSubstRealClass (pairBody)

abbrev Uses (n : Nat) (a : NumTm) := ∀ i ∈ StockScopedNumber.uses a, i < n

theorem object {k n : Nat} {C : Br} {H : Frame} (kpos : 0 < k)
    (T : NumFrame k C H n) (u : NumTm) (d : Uses n u) (rev : Bool) :
    OK k [] (num (if rev then H.namesR else H.namesL) u) (.obj 0) := by
  apply numTyped kpos u
  intro i ui
  obtain ⟨v,_,e⟩ := T i (d i ui)
  cases rev
  · simpa only [Bool.false_eq_true,ite_false,← e.lhs] using e.left.dest
  · simpa only [ite_true,← e.rhs] using e.right.dest

theorem eqFromFrame {k n : Nat} {H : Frame} {C : Br} {i j : Nat} {a b : NumTm}
    (posk : 0 < k) (wf : well k C = true) (T : NumFrame k C H n)
    (ua : Uses n a) (ub : Uses n b) (ports : Ports H (.eqN a b) C i j) :
    Cap k H (.eqN a b) C := by
  let x := num H.namesL a
  let y := num H.namesL b
  let lx := E.number x
  let ly := E.number y
  let e := E.eq x y
  let D := [pos ly,pos e,pos lx,pos (.conj ly e)]++C
  obtain ⟨da,la,ca,ea⟩ := StockNatMatrixLineTotal.lineSome posk a (T.uses a ua)
  obtain ⟨db,lb,cb,eb⟩ := StockNatMatrixLineTotal.lineSome posk b (T.uses b ub)
  let q := eqNeed H a b C da db
  have base : typed k C := well_iff.mp wf
  have root : OK k [] (.conj lx (.conj ly e)) .fm := base _ (memAt ports.a)
  obtain ⟨hN,hE⟩ := conjInv root
  obtain ⟨hM,hQ⟩ := conjInv hE
  have wD : well k D = true := well_iff.mpr <|
    consPos (consPos (consPos (consPos base hE) hN) hQ) hM
  have parent : NumFrame k D H n := T.prefix _
  have lx' : q.l.value = num H.namesR a := parent.values a ua true
  have ly' : q.r.value = num H.namesR b := parent.values b ub true
  have loc : q.roof[4+j]? = some (neg (.equality .nat q.l.value q.r.value)) := by
    rw [lx',ly']
    exact (hereOrOld [pos ly,pos e,pos lx,pos (.conj ly e)] C j).trans ports.b
  have eq : q.line.ends = (q.l.value,q.r.value) := by
    rw [lx',ly']
    simp [q,eqNeed,Line.ends,ea,eb]
  have aca : da.check k D = true :=
    lineMono da (fun _ hv => List.mem_append_right [pos ly,pos e,pos lx,pos (.conj ly e)] hv) ca
  have acb : db.check k D = true :=
    lineMono db (fun _ hv => List.mem_append_right [pos ly,pos e,pos lx,pos (.conj ly e)] hv) cb
  have hyp : (Line.hyp x y).check k D = true := decide_eq_true (List.Mem.tail _ (List.Mem.head _))
  have ch : q.line.check k q.roof = true := by
    change (Line.trans (.sym da) (.trans (.hyp x y) db)).check k D = true
    have inner : (Line.trans (.hyp x y) db).check k D = true := by
      rw [Line.check,hyp,acb]
      simp [Line.ends,eb,y]
    rw [Line.check,inner]
    simp only [Line.check,aca,Line.ends,ea,eb,show num H.namesL a = x from rfl,decide_true,Bool.and_self]
  exact equalityCap ports la lb (4+j)
    ⟨wD,loc,eq,ch,parent.basis a ua true,parent.basis b ub true⟩


theorem openedCallType {k : Nat} {R a b : E} {C : Br} (wf : well k C = true)
    (present : pos (.guard .real R) ∈ C) (ha : OK k [] a (.obj 0))
    (hb : OK k [] b (.obj 0)) (closed : ClosedAt 0 R) :
    OK k [] (.all 0 (E.plug a 1 (pairBody .nat R))) .fm ∧
      OK k [] (.arr (.equality .nat a b) (.iff (.ap R a) (.ap R b))) .fm := by
  have guard : OK k [] (.all 0 (.all 0 (pairBody .nat R))) .fm := (well_iff.mp wf) _ present
  cases guard with
  | all _ inner =>
    have first : OK k [] (.all 0 (E.plug a 1 (pairBody .nat R))) .fm := plugGround inner ha
    refine ⟨first,?_⟩
    cases first with
    | all _ next =>
      have x := plugGround next hb
      rw [openPair closed (closedOfOK ha) (closedOfOK hb)] at x
      exact x

theorem memberFromFrame {k n : Nat} {H : Frame} {C : Br} {i j v : Nat} {u : NumTm}
    (hk : 0 < k) (wf : well k C = true) (N : NumFrame k C H n)
    (use : Uses n u) (ports : Ports H (.memN u v) C i j)
    (owner : H.namesL .real v = H.namesR .real v)
    (guard : H.guardAt .real v C (H.namesL .real v) = true)
    (closed : ClosedAt 0 (H.namesL .real v)) :
    Cap k H (.memN u v) C := by
  let R := H.namesL .real v
  let a := num H.namesL u
  let b := num H.namesR u
  let cmp := E.equality .nat a b
  let I := E.iff (.ap R a) (.ap R b)
  let raw' := E.plug a 1 (pairBody .nat R)
  let D := lowRoof R a b C
  have x : OK k [] a (.obj 0) := object hk N u use false
  have y : OK k [] b (.obj 0) := object hk N u use true
  obtain ⟨d,select,check,ends⟩ := StockNatMatrixLineTotal.lineSome hk u (N.uses u use)
  obtain ⟨outer,inner⟩ := openedCallType wf (guardAtHit guard) x y closed
  have body : OK k [] (.conj cmp (.neg I)) .fm := by
    cases inner with | neg A => exact A
  have code : OK k [] cmp .fm := (conjInv body).1
  have wD : well k D = true := well_iff.mpr
    (consNeg (consNeg (consPos (consPos (well_iff.mp wf) outer) inner) body) code)
  have pref : NumFrame k D H n :=
    N.prefix [neg cmp,neg (.conj cmp (.neg I)),pos (.arr cmp I),pos (.all 0 raw')]
  let q := memberNeed H u v C d
  have A : q.l.value = a := pref.values u use false
  have B : q.r.value = b := pref.values u use true
  have here : q.roof[0]? = some (neg (.equality .nat q.l.value q.r.value)) := by rw [A,B]; rfl
  have clk : d.check k q.roof = true :=
    lineMono d (fun _ x => List.mem_append_right [neg cmp,neg (.conj cmp (.neg I)),pos (.arr cmp I),pos (.all 0 raw')] x) check
  have ord : q.line.ends = (q.l.value,q.r.value) := by rw [A,B]; exact ends
  exact memberCap ports owner guard select closed x y
    (accepts wD here ord clk (pref.basis u use false) (pref.basis u use true))

end StockNatCovAtomicFrame
