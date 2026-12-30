import StockPANumberProgramShift

/-! Both passive old-Number tester proof branches are accounted for.
Each branch uses the exact renewed Fresh bound of its current roof. -/
namespace StockPAOldGuardShift
open Z3Source RichGentzen RichGentzen.Signed StockPAOuterShift StockPAZeroShift
open StockPATesterShift StockPANumberProgramShift
open StockScopeFieldShift (Aligned alignPos alignNeg freshMatch)
open StockPALeavesSymbolicThree (impF impT rightF leftT testBody invMatrix stepBody)
open StockPALeavesSymbolicSix
local notation "S" => StockScopeFieldShift.shift

private theorem cong₂ (f : Tree → Tree → Tree) {a b c d : Tree}
    (x : a = b) (y : c = d) : f a c = f b d := by cases x; cases y; rfl

theorem closeTail {n : Nat} {p q : Tester} (h : Pair n p q) (a : E) :
    Continuation n (fun _ => StockPALeavesSymbolicSix.close p (S n a))
      (fun _ => StockPALeavesSymbolicSix.close q a) :=
  fun _ => closeEq h a

theorem invariantCheck {n : Nat} {p q : Tester} (h : Pair n p q) {C D : Br}
    (outer : Aligned n C D) : invBranch p C = tree n (invBranch q D) := by
  let W := q.witness
  let raw := invMatrix W
  let na := bound D
  let a := E.p 0 na
  let rawA := E.plug a 1 raw
  let A := neg (.all 0 rawA)::D
  let A' := neg (S n (.all 0 rawA))::C
  let nb := bound A
  let b := E.p 0 nb
  let aa := E.ap W a
  let bb := E.ap W b
  let ab := E.arr aa bb
  let ba := E.arr bb aa
  let e := E.eq a b
  let pp := E.conj ab ba
  have wh : p.witness = S n W := witnessEq h
  have aline : bound C = n+na := outer
  have AAlign : Aligned n A' A := alignNeg outer _
  have bline : bound A' = n+nb := AAlign
  have Raw : invMatrix (S n W) = S n raw := (invM n W).symm
  have RawA : E.plug (.p 0 (n+na)) 1 (S n raw) = S n rawA := by
    exact (StockScopeFieldShift.plug n raw a 1).symm
  have V := rightFrame (alignNeg AAlign (.arr e pp)) e pp
  have there := rightFrame (alignNeg V ab) aa bb
  have back := rightFrame (alignNeg V ba) bb aa
  have F := enterPos h a (enterNeg h b
    (h.2.2.2.2.2 a b (.hyp a b) _ _ (closeTail h b))) there
  have B := enterPos h b (enterNeg h a
    (h.2.2.2.2.2 b a (.sym (.hyp a b)) _ _ (closeTail h a))) back
  have bline' : bound (neg (.all 0 (S n rawA))::C) = n+nb := bline
  simp only [invBranch,wh,aline,Raw,RawA,bline']
  suffices ∀ l r, (l = tree n (enterT q a (rightF aa bb (neg ab ::
      rightF e pp (neg (E.arr e pp)::A)))
      (fun f' => enterF q b f' (fun f'' => q.move a b (.hyp a b) f''
        (fun _ => StockPALeavesSymbolicSix.close q b))))) →
    (r = tree n (enterT q b (rightF bb aa (neg ba ::
      rightF e pp (neg (E.arr e pp)::A)))
      (fun r' => enterF q a r' (fun r'' => q.move b a (.sym (.hyp a b)) r''
        (fun _ => StockPALeavesSymbolicSix.close q a))))) →
    Tree.fresh 0 (.all 0 (S n raw)) (n+na) (Tree.fresh 0 (S n rawA) (n+nb)
      (impF (S n e) (S n pp) (.andF (S n ab) (S n ba)
        (impF (S n aa) (S n bb) l) (impF (S n bb) (S n aa) r)))) =
      tree n (invBranch q D) by
    have literal := this _ _ F B
    simpa only [StockScopeFieldShift.shift,line,E.arr,invBranch,a,b,e,pp,aa,bb,ab,ba,A'] using literal
  intro l r lhs rhs
  rw [lhs,rhs]
  rfl

theorem inductionCheck {n : Nat} {p q : Tester} (h : Pair n p q) {C D : Br}
    (outer : Aligned n C D) : indBranch p C = tree n (indBranch q D) := by
  let W := q.witness
  let Z := E.ap W .zero
  let A := neg (stepBody W)::D
  let A' := neg (S n (stepBody W))::C
  let na := bound A
  let a := E.p 0 na
  let aa := E.ap W a
  let bb := E.ap W (.succ a)
  have wh : p.witness = S n W := witnessEq h
  have f := alignNeg outer Z
  have AAlign : Aligned n A' A := alignNeg outer _
  have aBind : bound A' = n+na := AAlign
  have fw := rightFrame (alignNeg AAlign (.arr aa bb)) aa bb
  have base := enterNeg h .zero (h.2.2.2.1 _ _ (closeTail h .zero)) f
  have step := enterPos h a (enterNeg h (.succ a)
    (h.2.2.2.2.1 a _ _ (closeTail h (.succ a)))) fw
  unfold indBranch
  dsimp only
  rw [wh,← stepB,← stepArg,aBind]
  change Tree.andF (S n Z) (S n (stepBody W)) _
    (Tree.fresh 0 (S n (stepRaw W)) (n+na) (impF (S n aa) (S n bb) _)) = _
  refine (cong₂ (fun l r => Tree.andF (S n Z) (S n (stepBody W)) l
    (Tree.fresh 0 (S n (stepRaw W)) (n+na) (impF (S n aa) (S n bb) r))) base step).trans ?_
  rfl

theorem guardCheck {n : Nat} {p q : Tester} (h : Pair n p q) {C D : Br}
    (outer : Aligned n C D) : guardBranch p C = tree n (guardBranch q D) := by
  let W := q.witness
  let i := E.invariant W
  let j := E.induct W
  have I := invariantCheck h (alignNeg outer i)
  have J := inductionCheck h (alignNeg outer j)
  unfold guardBranch
  rw [witnessEq h,← invar,← induc]
  exact cong₂ (Tree.andF (S n i) (S n j)) I J

theorem oldGuard (n : Nat) : Legacy n := by
  intro a p q h f g done C D outer
  let W := q.witness
  let G := E.conj (E.invariant W) (E.induct W)
  let M := E.ap W a
  have roof := alignPos outer (.arr G M)
  have L := guardCheck h (leftTrue roof G M)
  have R := enterPos h a done (rightTrue roof G M)
  unfold fromOldNumber
  simp only [witnessEq h, ← invar,← induc]
  change Tree.allT 1 (testBody (S n a)) (S n W)
    (impT (S n G) (S n M) _ _) = _
  refine (cong₂ (fun l r => Tree.allT 1 (testBody (S n a)) (S n W)
    (impT (S n G) (S n M) l r)) L R).trans ?_
  rw [← tst n a]
  rfl

#print axioms invariantCheck
#print axioms inductionCheck
#print axioms oldGuard

end StockPAOldGuardShift
