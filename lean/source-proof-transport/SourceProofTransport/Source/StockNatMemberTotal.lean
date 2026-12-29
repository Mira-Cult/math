import SourceProofTransport.Source.StockNatMemberProof

/-! The actual NatMatrixCov member branch with one prepared NatPair.
For arbitrary authored Nat term syntax, exact typed support profiles
yield material without assuming a completed member proof. -/
namespace StockNatMemberTotal
open Z3Source RichGentzen RichGentzen.Signed
open StockNatMatrixCov (Frame Plan NatPair NatPair.roof NumPlan)
open StockNatMemberProof StockPreparedNatPair StockLinkedNumberTotal StockGroundTarget
open StockPALeavesSymbolicThree (impT leftT)
open StockEqSubstRealClass (pairBody forward)

namespace N
abbrev natMember := StockNatMatrixCov.natMember
abbrev guardAt := StockNatMatrixCov.Frame.guardAt
abbrev numPlan := StockNatMatrixCov.numPlan
abbrev scopedLine := StockNatMatrixCov.scopedLine
end N

def memberNeed (H : Frame) (u : NumTm) (j : Nat) (C : Br) (d : Line) : NatPair :=
  let R := H.namesL .real j
  let G := lowRoof R (num H.namesL u) (num H.namesR u) C
  ⟨G,N.numPlan H G u false,N.numPlan H G u true,d⟩

def memberPlan (H : Frame) (u : NumTm) (j : Nat) (C : Br) (d : Line) : Plan :=
  let R := H.namesL .real j
  let a := num H.namesL u
  let b := num H.namesR u
  ⟨forward .nat R a b C (fun _ => .bot),
    [⟨[0,0,0,0],memberNeed H u j C d⟩]⟩

theorem prepared {H : Frame} {u : NumTm} {j : Nat} {C : Br} {d : Line}
    (unchanged : H.namesL .real j = H.namesR .real j)
    (guard : H.guardAt .real j C (H.namesL .real j) = true)
    (line : N.scopedLine H u = some d) :
    N.natMember H u j C = some (memberPlan H u j C d) := by
  have no : ¬ (H.namesL .real j ≠ H.namesR .real j ∨
      ¬ H.guardAt .real j C (H.namesL .real j)) := by
    intro e
    rcases e with left | right
    · exact left unchanged
    · exact right guard
  unfold N.natMember StockNatMatrixCov.natMember
  dsimp only
  rw [show StockNatMatrixCov.scopedLine H u = some d from line]
  simp only [ite_eq_right no,bind,Option.bind_some,Option.pure_def]
  rfl

theorem guardAtHit {H : Frame} {s : SortTy} {j : Nat} {C : Br} {x : E}
    (h : H.guardAt s j C x = true) : pos (.guard s x) ∈ C := by
  obtain ⟨c,_,hit⟩ := List.any_eq_true.mp h
  have q : C[C.length-c.fromTail]? = some (pos (.guard s x)) :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp hit).2
  exact memAt q

theorem exactPlug {k : Nat} (H : Frame) (u : NumTm) (j : Nat) (C : Br) (d : Line) (p : Tree)
    (hh : ClosedAt 0 (H.namesL .real j)) (ha : ClosedAt 0 (num H.namesL u))
    (hb : ClosedAt 0 (num H.namesR u))
    (aud : p.audit k (memberNeed H u j C d).roof = true) :
    StockNatMatrixCov.plugAt k ⟨[0,0,0,0],memberNeed H u j C d⟩ p C
      (memberPlan H u j C d).draft [0,0,0,0] =
    some (forward .nat (H.namesL .real j) (num H.namesL u) (num H.namesR u) C (fun _ => p)) := by
  let a := num H.namesL u
  let b := num H.namesR u
  let R := H.namesL .real j
  let raw := pairBody .nat R
  have first : E.plug a 0 (.all 0 raw) = .all 0 (E.plug a 1 raw) := rfl
  have second : E.plug b 0 (E.plug a 1 raw) =
      E.arr (.equality .nat a b) (E.iff (.ap R a) (.ap R b)) := openPair hh ha hb
  unfold memberPlan forward
  dsimp only
  simp only [StockNatMatrixCov.plugAt,impT,SortTy.level,Option.map_map]
  let z := E.equality .nat a b
  let I := E.iff (.ap R a) (.ap R b)
  let G := neg z::neg (.conj z (.neg I))::pos (E.plug b 0 (E.plug a 1 raw))::
    pos (E.plug a 0 (.all 0 raw))::C
  have pairRoof : G = (memberNeed H u j C d).roof := by
    dsimp only [G]
    rw [first,second]
    rfl
  change Option.map _ (if decide (G = (memberNeed H u j C d).roof) && p.audit k G then some p else none) = _
  rw [pairRoof]
  simp [aud]

theorem solveFromPrepared {k : Nat} (H : Frame) (u : NumTm) (j : Nat) (C : Br) (d : Line)
    (hk : 1 < k) (wellC : well k C = true)
    (unchanged : H.namesL .real j = H.namesR .real j)
    (guard : H.guardAt .real j C (H.namesL .real j) = true)
    (line : N.scopedLine H u = some d)
    (hR : ClosedAt 0 (H.namesL .real j))
    (aOK : OK k [] (num H.namesL u) (.obj 0)) (bOK : OK k [] (num H.namesR u) (.obj 0))
    (input : pos (.ap (H.namesL .real j) (num H.namesL u)) ∈ C)
    (output : neg (.ap (H.namesL .real j) (num H.namesR u)) ∈ C)
    (typed : let q := memberNeed H u j C d
      q.l.value = num H.namesL u ∧ q.r.value = num H.namesR u ∧
      well k q.roof = true ∧ d.check k q.roof = true ∧
      d.ends = (num H.namesL u,num H.namesR u) ∧ Base k q.l q.roof ∧ Base k q.r q.roof) :
    ∃ p T, N.natMember H u j C = some p ∧
      StockNatMatrixCov.solve k C p = some T ∧ T.audit k C = true := by
  let R := H.namesL .real j
  let a := num H.namesL u
  let b := num H.namesR u
  let q := memberNeed H u j C d
  let G := lowRoof R a b C
  have qroof : q.roof = G := rfl
  obtain ⟨eqA,eqB,wellG,ld,ends,L,V⟩ := typed
  have rE : neg (.equality .nat q.l.value q.r.value) ∈ q.roof := by
    rw [eqA,eqB,qroof]
    exact List.Mem.head _
  have ee : q.line.ends = (q.l.value,q.r.value) := by
    rw [eqA,eqB]; exact ends
  obtain ⟨p,picked,audit⟩ := solveSome k q hk wellG rE ld ee L V
  let T := forward .nat R a b C (fun _ => p)
  have check : T.check k C = true :=
    forwardChecked hR aOK bOK (guardAtHit guard) input output (Bool.and_eq_true_iff.mp audit).2
  have ap : T.audit k C = true := Bool.and_eq_true_iff.mpr ⟨wellC,check⟩
  refine ⟨memberPlan H u j C d,T,prepared unchanged guard line,?_,ap⟩
  have openSite := exactPlug H u j C d p hR (closedOfOK aOK) (closedOfOK bOK) audit
  have step : StockNatMatrixCov.plugAt k ⟨[0,0,0,0],q⟩ p C
      (forward .nat R a b C (fun _ => .bot)) [0,0,0,0] = some T := openSite
  have fills : (memberPlan H u j C d).holes.mapM (fun h => h.need.solve k) = some [p] := by
    change ([StockNatMatrixCov.Hole.mk [0,0,0,0] q]).mapM (fun h => h.need.solve k) = _
    simp [picked]
  unfold StockNatMatrixCov.solve
  rw [fills]
  simp only [bind, Option.bind_some, Option.pure_def, memberPlan, List.zip_cons_cons,
      List.zip_nil_left, List.foldlM_cons, List.foldlM_nil]
  change ((StockNatMatrixCov.plugAt k ⟨[0,0,0,0],q⟩ p C (forward .nat R a b C (fun _ => .bot))
    [0,0,0,0]).bind (fun init => some init)).bind (fun t => if t.audit k C then some t else none) = some T
  rw [step]
  simp [ap]

end StockNatMemberTotal

