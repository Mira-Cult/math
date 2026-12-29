import SourceProofTransport.Source.StockPALeavesSymbolicThree
import SourceProofTransport.Source.StockPALeavesSymbolicSix
import SourceProofTransport.Source.StockGroundTarget

/-! Private unrun symbolic checker proofs for the Number transport
primitives. No concrete decision, no semantic Number interpretation. -/
namespace StockLocalNumberCheck
open Z3Source RichGentzen RichGentzen.Signed StockGroundTarget
open StockPALeavesSymbolicThree (impF impT rightF leftT testBody invMatrix stepBody moveClose)
open StockPALeavesSymbolicSix (rightT)

theorem lineMono {k : Nat} {C D : Br} (d : Line)
    (sub : ∀ m ∈ C, m ∈ D) (h : d.check k C = true) : d.check k D = true := by
  induction d with
  | hyp x y => exact decide_eq_true (sub _ (of_decide_eq_true h))
  | refl | addZ | mulZ | addS | mulS => exact h
  | sym _ ih | succ _ ih => exact ih h
  | add _ _ ih jh | mul _ _ ih jh =>
    simp only [Line.check,Bool.and_eq_true] at h ⊢
    exact ⟨ih h.1,jh h.2⟩
  | trans _ _ ih jh =>
    simp only [Line.check,Bool.and_eq_true] at h ⊢
    exact ⟨⟨ih h.1.1,jh h.1.2⟩,h.2⟩
  | inj _ _ _ ih =>
    simp only [Line.check,Bool.and_eq_true] at h ⊢
    exact ⟨ih h.1,h.2⟩

theorem allTChecked {k s : Nat} {C : Br} {a w : E} {t : Tree}
    (h : pos (.all s a) ∈ C) (hw : OK k [] w (.obj s))
    (p : t.check k (pos (E.plug w 0 a)::C) = true) :
    (Tree.allT s a w t).check k C = true := by
  simp [Tree.check,h,hw.check,p]

theorem freshChecked {k s n : Nat} {C : Br} {a : E} {t : Tree}
    (h : neg (.all s a) ∈ C) (hn : bound C ≤ n)
    (p : t.check k (neg (E.plug (.p s n) 0 a)::C) = true) :
    (Tree.fresh s a n t).check k C = true := by
  simp [Tree.check,h,hn,p]

theorem andTChecked {k : Nat} {C : Br} {a b : E} {t : Tree}
    (h : pos (.conj a b) ∈ C)
    (p : t.check k (pos a::pos b::C) = true) :
    (Tree.andT a b t).check k C = true := by
  simp [Tree.check,h,p]

theorem impTChecked {k : Nat} {C : Br} {a b : E} {p q : Tree}
    (h : pos (E.arr a b) ∈ C)
    (hp : p.check k (leftT a b C) = true)
    (hq : q.check k (rightT a b C) = true) :
    (impT a b p q).check k C = true := by
  let e := E.conj a (.neg b)
  have h' : pos (.neg e) ∈ C := h
  have hp' : p.check k (neg a::neg e::C) = true := hp
  have hq' : q.check k (pos b::neg (.neg b)::neg e::C) = true := hq
  change (Tree.notT e (.andF a (.neg b) p (.notF b q))).check k C = true
  simp [Tree.check,h',hp',hq',e]

theorem moveCloseChecked {k : Nat} {C : Br} {Q a b : E} {d : Line}
    (hQ : ClosedAt 0 Q) (ha : OK k [] a (.obj 0)) (hb : OK k [] b (.obj 0))
    (inv : pos (E.invariant Q) ∈ C)
    (src : pos (.ap Q a) ∈ C) (dst : neg (.ap Q b) ∈ C)
    (hd : d.check k C = true) (ends : d.ends = (a,b)) :
    (moveClose Q a b d).check k C = true := by
  let A := E.ap Q a
  let B := E.ap Q b
  let f := E.arr A B
  let g := E.arr B A
  let e := E.eq a b
  let I := E.conj f g
  let raw := invMatrix Q
  let raw' := E.plug a 1 raw
  let D := pos (E.arr e I)::pos (.all 0 raw')::C
  let F := pos f::pos g::rightT e I D
  have uq : Q.up2 = Q := by simp [E.up2,closedUp hQ]
  have qa : E.plug a 1 Q = Q := closedPlug (closedMono hQ (by omega)) a
  have qb : E.plug b 0 Q = Q := closedPlug hQ b
  have ab : E.plug b 0 a = a := closedPlug (closedOfOK ha) b
  have inst : E.plug b 0 raw' = E.arr e I := by
    simp [raw',raw,invMatrix,e,I,f,g,A,B,E.arr,E.iff,E.plug,uq,qa,qb,ab]
  have deq : d.check k (leftT e I D) = true :=
    lineMono d (by intro m hm; simp [leftT,D,hm]) hd
  have clE : (Tree.clashE d).check k (leftT e I D) = true := by
    simp only [Tree.check,deq,ends,Bool.true_and]
    exact decide_eq_true (show neg e ∈ leftT e I D from List.Mem.head _)
  have clA : (Tree.clash Q a).check k (leftT A B F) = true := by
    simp [Tree.check,leftT,rightT,F,D,A,src]
  have clB : (Tree.clash Q b).check k (rightT A B F) = true := by
    simp [Tree.check,rightT,F,D,B,dst]
  have hForward : (impT A B (.clash Q a) (.clash Q b)).check k F = true :=
    impTChecked (show pos f ∈ F from List.Mem.head _) clA clB
  have hPair :
      (Tree.andT f g (impT A B (.clash Q a) (.clash Q b))).check k
        (rightT e I D) = true := by
    exact andTChecked (by simp [rightT,I]) hForward
  have hEq :
      (impT e I (.clashE d)
        (.andT f g (impT A B (.clash Q a) (.clash Q b)))).check k D = true :=
    impTChecked (by simp [D]) clE hPair
  unfold moveClose
  apply allTChecked inv ha
  apply allTChecked (a := raw') (C := pos (.all 0 raw') :: C)
    (List.Mem.head _) hb
  change (impT e I (.clashE d) (.andT f g (impT A B (.clash Q a) (.clash Q b)))).check
    k (pos (E.plug b 0 raw') :: pos (.all 0 raw') :: C) = true
  rw [inst]
  exact hEq

theorem openedTest {Q a : E} (hQ : ClosedAt 0 Q) (ha : ClosedAt 0 a) :
    E.plug Q 0 (testBody a) =
      E.arr (.conj (E.invariant Q) (E.induct Q)) (.ap Q a) := by
  have i : E.plug Q 0 (E.invariant (.slot 0)) = E.invariant Q := by
    simpa [plugAction,E.plug] using mapInv (plugAction Q hQ) 0 (.slot 0)
  have j : E.plug Q 0 (E.induct (.slot 0)) = E.induct Q := by
    simpa [plugAction,E.plug] using mapInd (plugAction Q hQ) 0 (.slot 0)
  calc
    E.plug Q 0 (testBody a) =
        E.arr (.conj (E.plug Q 0 (E.invariant (.slot 0)))
                        (E.plug Q 0 (E.induct (.slot 0))))
          (.ap (E.plug Q 0 (.slot 0)) (E.plug Q 0 (a.up 0))) := rfl
    _ = _ := by simp only [i,j,E.plug,closedUp ha,closedPlug ha Q,ite_true]

/-- Generic exact local Number lemma: a checked oriented line from zero
suffices for this chosen literal tester recipe, without N(b) in scope. -/
theorem numberFromZeroChecked {k : Nat} {C : Br} {b : E} {d : Line}
    (hn : neg (E.number b) ∈ C) (hb : OK k [] b (.obj 0))
    (hk : 1 < k) (hd : d.check k C = true) (ends : d.ends = (.zero,b)) :
    (StockPALeavesSymbolicThree.numberFromZero C b d).check k C = true := by
  let n := bound C
  let Q := E.p 1 n
  let i := E.invariant Q
  let j := E.induct Q
  let G := E.conj i j
  let m := E.ap Q b
  let base := E.ap Q .zero
  let step := stepBody Q
  let C₁ := neg (E.arr G m)::C
  let F := rightF G m C₁
  let D := pos i::pos j::F
  let K := pos base::pos step::D
  have hQ : ClosedAt 0 Q := trivial
  have eT : E.plug Q 0 (testBody b) = E.arr G m := openedTest hQ (closedOfOK hb)
  have k0 : 0 < k := by omega
  have zOK : OK k [] .zero (.obj 0) := .zero k0
  have dk : d.check k K = true :=
    lineMono d (by intro v hv; simp [K,D,F,rightF,C₁,hv]) hd
  have hmove : (moveClose Q .zero b d).check k K = true :=
    moveCloseChecked hQ zOK hb (by simp [K,D,i]) (by simp [K,base])
      (by simp [K,D,F,rightF,m]) dk ends
  have stepShell : (Tree.andT base step (moveClose Q .zero b d)).check k D = true :=
    andTChecked (by simp [D,j,base,step,E.induct,stepBody]) hmove
  have guardShell :
      (Tree.andT i j (.andT base step (moveClose Q .zero b d))).check k F = true :=
    andTChecked (by simp [F,rightF,G]) stepShell
  have impShell :
      (impF G m (.andT i j (.andT base step (moveClose Q .zero b d)))).check k C₁ = true :=
    StockCanonicalSpec.impF_check (by simp [C₁]) guardShell
  unfold StockPALeavesSymbolicThree.numberFromZero
  apply freshChecked hn (Nat.le_refl _)
  change (impF G m (.andT i j (.andT base step (moveClose Q .zero b d)))).check
    k (neg (E.plug Q 0 (testBody b)) :: C) = true
  rw [eT]
  exact impShell


/-- Arbitrary typed original ordered Number support and arbitrary
checked line. Literal NumberFrom does not ask for a proof of N(b). -/
theorem numberFromChecked {k : Nat} {C : Br} {a b : E} {d : Line}
    (source : pos (E.number a) ∈ C) (target : neg (E.number b) ∈ C)
    (aOK : OK k [] a (.obj 0)) (bOK : OK k [] b (.obj 0))
    (hk : 1 < k) (hd : d.check k C = true) (de : d.ends = (a,b)) :
    (StockPALeavesSymbolicThree.numberFrom C a b d).check k C = true := by
  let n := bound C
  let Q := E.p 1 n
  let i := E.invariant Q
  let j := E.induct Q
  let G := E.conj i j
  let m := E.ap Q b
  let old := E.ap Q a
  let C₁ := neg (E.arr G m)::C
  let F := rightF G m C₁
  let D := pos i::pos j::F
  let B := pos (E.arr G old)::D
  let K := rightT G old B
  have hQ : ClosedAt 0 Q := trivial
  have qOK : OK k [] Q (.obj 1) := .p hk
  have qt : OT (RichGentzen.plain k) .real Q (fun _ => RichGentzen.fresh k .real n) := by
    simpa [Q,RichGentzen.fresh_tag,SortTy.level] using
      (OT.const (RichGentzen.plain k) (RichGentzen.fresh k .real n) hk)
  have gOK : OK k [] G .fm := .conj (qt.inv hk).wf (qt.ind hk).wf
  have guard :
      (StockCanonicalSpec.identity G (leftT G old B)).check k (leftT G old B) = true :=
    StockCanonicalSpec.identity_check gOK
      (by simp [leftT,B,D,F,rightF]) (by simp [leftT])
  have kd : d.check k K = true :=
    lineMono d (by intro m hm; simp [K,rightT,B,D,F,rightF,C₁,hm]) hd
  have yes : (moveClose Q a b d).check k K = true :=
    moveCloseChecked hQ aOK bOK (by simp [K,rightT,B,D,i])
      (by simp [K,rightT,old]) (by simp [K,rightT,B,D,F,rightF,m]) kd de
  have ip :
      (impT G old (StockCanonicalSpec.identity G (leftT G old B))
          (moveClose Q a b d)).check k B = true :=
    impTChecked (by simp [B]) guard yes
  have aa : E.plug Q 0 (testBody a) = E.arr G old := openedTest hQ (closedOfOK aOK)
  have bb : E.plug Q 0 (testBody b) = E.arr G m := openedTest hQ (closedOfOK bOK)
  have read :
      (Tree.allT 1 (testBody a) Q
        (impT G old (StockCanonicalSpec.identity G (leftT G old B))
          (moveClose Q a b d))).check k D = true := by
    apply allTChecked (by change pos (E.number a) ∈ D; simp [D,F,rightF,C₁,source]) qOK
    rw [aa]
    exact ip
  have inner :
      (Tree.andT i j (.allT 1 (testBody a) Q
        (impT G old (StockCanonicalSpec.identity G (leftT G old B))
          (moveClose Q a b d)))).check k F = true :=
    andTChecked (by simp [F,rightF,G]) read
  unfold StockPALeavesSymbolicThree.numberFrom
  apply freshChecked target (Nat.le_refl _)
  change (impF G m (.andT i j (.allT 1 (testBody a) Q
    (impT G old (StockCanonicalSpec.identity G (leftT G old B)) (moveClose Q a b d))))).check
    k (neg (E.plug Q 0 (testBody b)) :: C) = true
  rw [bb]
  exact StockCanonicalSpec.impF_check (by simp) inner

end StockLocalNumberCheck
