import SourceProofTransport.Source.StockNatMatrixCov
import SourceProofTransport.Source.StockPreparedNatPair

/-! Generic lowest changing Nat member atom. The actual observer is an
inherited nominal Real, not interpreted by any evaluator. -/
namespace StockNatMemberProof
open Z3Source RichGentzen RichGentzen.Signed
open StockGroundTarget StockLocalNumberCheck StockTesterGoodGuards StockPreparedNatPair
open StockPALeavesSymbolicThree (impT leftT)
open StockPALeavesSymbolicSix (rightT)
open StockEqSubstRealClass (pairBody forward)

def lowRoof (R a b : E) (C : Br) : Br :=
  let A := E.ap R a
  let B := E.ap R b
  let e := E.equality .nat a b
  let J := E.iff A B
  let raw := pairBody .nat R
  let D := pos (.arr e J)::pos (.all 0 (E.plug a 1 raw))::C
  leftT e J D

theorem openPair {R a b : E} (hR : ClosedAt 0 R) (ha : ClosedAt 0 a) (hb : ClosedAt 0 b) :
    E.plug b 0 (E.plug a 1 (pairBody .nat R)) =
      E.arr (.equality .nat a b) (E.iff (.ap R a) (.ap R b)) := by
  let L := plugAction a ha
  let M := plugAction b hb
  have la : L.act 1 (.slot 1) = a := rfl
  have lk : L.act 1 (.slot 0) = .slot 0 := L.slot_lt _ _ (by omega)
  have lb : M.act 0 (.slot 0) = b := rfl
  have ha' : M.act 0 a = a := closedPlug ha b
  have w : R.up2 = R := by simp [E.up2,closedUp hR]
  have lr : L.act 1 R = R := closedPlug (closedMono hR (by omega)) a
  have mr : M.act 0 R = R := closedPlug hR b
  change M.act 0 (L.act 1 (pairBody .nat R)) = _
  simp only [pairBody,w,E.arr,E.iff,L.conj,L.neg,L.ap,M.conj,M.neg,M.ap,mapEquality,
    la,lk,lb,ha',lr,mr]

theorem forwardChecked {k : Nat} {R a b : E} {C : Br} {p : Tree}
    (hR : ClosedAt 0 R) (ha : OK k [] a (.obj 0)) (hb : OK k [] b (.obj 0))
    (guard : pos (.guard .real R) ∈ C)
    (input : pos (.ap R a) ∈ C) (output : neg (.ap R b) ∈ C)
    (lower : p.check k (lowRoof R a b C) = true) :
    (forward .nat R a b C (fun _ => p)).check k C = true := by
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
  have opened : E.plug b 0 raw' = .arr e I := openPair hR (closedOfOK ha) (closedOfOK hb)
  have aC : (Tree.clash R a).check k (leftT A B F) = true := by
    simp [Tree.check,A,leftT,F,rightT,D,input]
  have bC : (Tree.clash R b).check k (rightT A B F) = true := by
    simp [Tree.check,B,F,rightT,D,output]
  have move : (impT A B (.clash R a) (.clash R b)).check k F = true :=
    impTChecked (show pos f ∈ F from List.Mem.head _) aC bC
  have pair : (Tree.andT f g (impT A B (.clash R a) (.clash R b))).check k (rightT e I D) = true :=
    andTChecked (show pos I ∈ rightT e I D from List.Mem.head _) move
  have done : (impT e I p (.andT f g (impT A B (.clash R a) (.clash R b)))).check k D = true :=
    impTChecked (List.Mem.head _) lower pair
  unfold forward
  apply allTChecked guard ha
  apply allTChecked (a := raw') (C := pos (.all 0 raw')::C) (List.Mem.head _) hb
  change (impT e I p (.andT f g (impT A B (.clash R a) (.clash R b)))).check k
    (pos (E.plug b 0 raw')::pos (.all 0 raw')::C) = true
  rw [opened]
  exact done

end StockNatMemberProof
