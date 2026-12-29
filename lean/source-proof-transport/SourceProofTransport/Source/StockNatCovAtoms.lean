import SourceProofTransport.Source.StockNatCovInduction
import SourceProofTransport.Source.StockNatMemberTotal

/-! The two moving atom heads compile one primitive signed NatPair, plus
logical shells around it. The contracts require exact lower data, not
successful covariance normalization or an arbitrary result. -/
namespace StockNatCovAtoms
open Z3Source RichGentzen RichGentzen.Signed StockGroundTarget
open StockNatMatrixCov
open StockNatCovGeometry (Valid)
open StockLinkedNumberTotal (memAt)
open StockNatCovInduction StockNatMemberTotal StockNatMemberProof
open StockPALeavesSymbolicThree (leftT)
open StockPALeavesSymbolicSix (rightT)
open StockEqSubstRealClass (pairBody forward)

theorem atNeed {k : Nat} {r : NatPair} (h : StockNatPairLicensed.accepts k r = true) :
    Valid k r.roof (reserve r) := .hole rfl rfl h

theorem liftMember {k : Nat} {R a b : E} {C : Br} {q : NatPair}
    (closed : ClosedAt 0 R) (ha : OK k [] a (.obj 0)) (hb : OK k [] b (.obj 0))
    (guard : pos (.guard .real R) ∈ C) (input : pos (.ap R a) ∈ C)
    (output : neg (.ap R b) ∈ C) (lowerRoof : q.roof = lowRoof R a b C)
    (license : StockNatPairLicensed.accepts k q = true) :
    Valid k C ⟨forward .nat R a b C (fun _ => .bot),[⟨[0,0,0,0],q⟩]⟩ := by
  let A := E.ap R a
  let B := E.ap R b
  let e := E.equality .nat a b
  let f := E.arr A B
  let g := E.arr B A
  let I := E.conj f g
  let raw := pairBody .nat R
  let raw' := E.plug a 1 raw
  let D := pos (.arr e I)::pos (.all 0 raw')::C
  let F := pos f::pos g::rightT e I D
  have opened : E.plug b 0 raw' = .arr e I := openPair closed (closedOfOK ha) (closedOfOK hb)
  have aC : (Tree.clash R a).check k (leftT A B F) = true := by
    simp [Tree.check,A,leftT,F,rightT,D,input]
  have bC : (Tree.clash R b).check k (rightT A B F) = true := by
    simp [Tree.check,B,F,rightT,D,output]
  have move : Valid k F (withImpT A B (ready (.clash R a)) (ready (.clash R b))) :=
    StockNatCovGeometry.impT (List.Mem.head _) (.ready aC) (.ready bC)
  have pair : Valid k (rightT e I D) (andT f g (withImpT A B (ready (.clash R a)) (ready (.clash R b)))) :=
    StockNatCovGeometry.andT (List.Mem.head _) move
  have hole : Valid k (leftT e I D) (reserve q) := by
    change Valid k (lowRoof R a b C) (reserve q)
    rw [← lowerRoof]
    exact atNeed license
  have done := StockNatCovGeometry.impT (a := e) (b := I) (C := D) (List.Mem.head _) hole pair
  have child : Valid k (pos (E.plug b 0 raw')::pos (.all 0 raw')::C)
      (withImpT e I (reserve q) (andT f g (withImpT A B (ready (.clash R a)) (ready (.clash R b))))) := by
    rw [opened]
    exact done
  have both := StockNatCovGeometry.allT guard ha
    (StockNatCovGeometry.allT (a := raw') (C := pos (.all 0 raw')::C) (List.Mem.head _) hb child)
  exact both

theorem memberCap {k : Nat} {H : Frame} {u : NumTm} {j : Nat} {C : Br} {d : Line}
    {i z : Nat} (ports : Ports H (.memN u j) C i z)
    (same : H.namesL .real j = H.namesR .real j)
    (old : H.guardAt .real j C (H.namesL .real j) = true)
    (line : scopedLine H u = some d)
    (closed : ClosedAt 0 (H.namesL .real j))
    (ha : OK k [] (num H.namesL u) (.obj 0))
    (hb : OK k [] (num H.namesR u) (.obj 0))
    (licensed : StockNatPairLicensed.accepts k (memberNeed H u j C d) = true) :
    Cap k H (.memN u j) C := by
  have input : pos (.ap (H.namesL .real j) (num H.namesL u)) ∈ C := memAt ports.a
  have output : neg (.ap (H.namesL .real j) (num H.namesR u)) ∈ C := by
    rw [same]
    exact memAt ports.b
  exact .memNat ⟨memberPlan H u j C d,StockNatMemberTotal.prepared same old line,
    liftMember closed ha hb (guardAtHit old) input output rfl licensed⟩

def eqNeed (H : Frame) (a b : NumTm) (C : Br) (dx dy : Line) : NatPair :=
  let x := num H.namesL a
  let y := num H.namesL b
  let lx := E.number x
  let ly := E.number y
  let e := E.eq x y
  let D := [pos ly,pos e,pos lx,pos (.conj ly e)]++C
  ⟨D,numPlan H D a true,numPlan H D b true,.trans (.sym dx) (.trans (.hyp x y) dy)⟩

theorem equalityCap {k : Nat} {H : Frame} {a b : NumTm} {C : Br} {dx dy : Line}
    {i j : Nat} (ports : Ports H (.eqN a b) C i j)
    (lineA : scopedLine H a = some dx) (lineB : scopedLine H b = some dy)
    (idx : Nat) (licensed : StockNatPlanShape.LicensedAt k (eqNeed H a b C dx dy) idx) :
    Cap k H (.eqN a b) C := by
  let x := num H.namesL a
  let y := num H.namesL b
  let lx := E.number x
  let ly := E.number y
  let e := E.eq x y
  let P := andT lx (.conj ly e) (andT ly e (reserve (eqNeed H a b C dx dy)))
  have signed : pos (.conj lx (.conj ly e)) ∈ C := memAt ports.a
  refine .eqNat ⟨P,?_,StockNatCovGeometry.andT signed (StockNatCovGeometry.andT
    (List.Mem.tail _ (List.Mem.head _)) (.inherited rfl rfl licensed))⟩
  simp [natEquality,lineA,lineB,bind,Option.bind,pure,P,x,y,lx,ly,e,eqNeed]

end StockNatCovAtoms
