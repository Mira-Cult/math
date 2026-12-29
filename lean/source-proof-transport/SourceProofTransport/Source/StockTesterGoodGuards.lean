import SourceProofTransport.Source.StockTesterGoodCore

/-! Private unrun exact checker proof of the actual Tester witness guard:
both Inv methods, base and successor of Ind, and old Number specialization. -/
namespace StockTesterGoodGuards
open Z3Source RichGentzen RichGentzen.Signed
open StockGroundTarget StockLocalNumberCheck StockTesterGoodCore
open StockPALeavesSymbolicThree (impF impT invMatrix stepBody leftT rightF testBody)
open StockPALeavesSymbolicSix (Tester enterT enterF close guardBranch invBranch indBranch
  fromOldNumber rightT stepRaw)

def NegContinues (k : Nat) (C : Br) (a : E) (f : Br → Tree) : Prop :=
  ∀ D, Above C D → neg a ∈ D → (f D).check k D = true

theorem leftAbove (a b : E) (C : Br) : Above C (leftT a b C) :=
  more C [neg a,neg (.conj a (.neg b))]

theorem rightFAbove (a b : E) (C : Br) : Above C (rightF a b C) :=
  more C [neg b,pos a,pos (.neg b),pos (.conj a (.neg b))]

theorem closeChecked {k q x C} (hp : pos (q.view x) ∈ C) (hn : neg (q.view x) ∈ C) :
    (close q x).check k C = true := by
  simpa [close,Tree.check,Tester.view] using And.intro hp hn

theorem enterTChecked {k Γ q v C f}
    (h : TesterGood k Γ q) (m : pos (.ap q.witness v) ∈ C)
    (c : Continues k C (q.view v) f) : (enterT q v C f).check k C = true := by
  cases e : q.drawn with
  | false =>
    have p : pos (q.view v) ∈ C := by
      simpa [Tester.witness,e,Tester.view,h.plain e v] using m
    simpa [enterT,e] using c C (same C) p
  | true =>
    have p : pos (.ap (.abs 0 (q.view (.slot 0))) v) ∈ C :=
      by simpa [Tester.witness,e] using m
    have z := c (pos (q.view v)::C) (more C [pos (q.view v)]) (List.Mem.head _)
    simp [enterT,e,Tree.check,p,h.viewPlug,z]

theorem enterFChecked {k Γ q v C f}
    (h : TesterGood k Γ q) (m : neg (.ap q.witness v) ∈ C)
    (c : NegContinues k C (q.view v) f) : (enterF q v C f).check k C = true := by
  cases e : q.drawn with
  | false =>
    have p : neg (q.view v) ∈ C := by
      simpa [Tester.witness,e,Tester.view,h.plain e v] using m
    simpa [enterF,e] using c C (same C) p
  | true =>
    have p : neg (.ap (.abs 0 (q.view (.slot 0))) v) ∈ C :=
      by simpa [Tester.witness,e] using m
    have z := c (neg (q.view v)::C) (more C [neg (q.view v)]) (List.Mem.head _)
    simp [enterF,e,Tree.check,p,h.viewPlug,z]

theorem andFChecked {k C a b p q}
    (m : neg (.conj a b) ∈ C)
    (l : p.check k (neg a::C) = true) (r : q.check k (neg b::C) = true) :
    (Tree.andF a b p q).check k C = true := by simp [Tree.check,m,l,r]

theorem invariantDirection {k Γ q a b C d}
    (h : TesterGood k Γ q) (hC : Above Γ C)
    (ha : OK k [] a (.obj 0)) (hb : OK k [] b (.obj 0))
    (m : neg (E.arr (.ap q.witness a) (.ap q.witness b)) ∈ C)
    (hd : d.check k C = true) (ends : d.ends = (a,b)) :
    (impF (.ap q.witness a) (.ap q.witness b)
      (enterT q a (rightF (.ap q.witness a) (.ap q.witness b) C)
        (fun D => enterF q b D (fun F => q.move a b d F (fun _ => close q b))))).check k C = true := by
  let A := E.ap q.witness a
  let B := E.ap q.witness b
  let F := rightF A B C
  have hF : Above C F := rightFAbove A B C
  apply StockCanonicalSpec.impF_check m
  apply enterTChecked h (show pos A ∈ F from List.Mem.tail _ (List.Mem.head _))
  intro D hD hp
  apply enterFChecked h (retain hD _ (show neg B ∈ F from List.Mem.head _))
  intro H hH hn
  have cH := chain (chain hF hD) hH
  apply h.moveOK (chain hC cH) ha hb (retain hH _ hp)
    (lineMono d (retain cH) hd) ends
  intro J hJ out
  exact closeChecked out (retain hJ _ hn)

theorem openInv {w a b : E} (hw : ClosedAt 0 w) (ha : ClosedAt 0 a) :
    E.plug b 0 (E.plug a 1 (invMatrix w)) =
      E.arr (.eq a b) (E.iff (.ap w a) (.ap w b)) := by
  have up : w.up2 = w := by simp [E.up2,closedUp hw]
  have pa : E.plug a 1 w = w := closedPlug (closedMono hw (by omega)) a
  have pb : E.plug b 0 w = w := closedPlug hw b
  simp [invMatrix,E.arr,E.iff,E.plug,up,pa,pb,closedPlug ha b]

theorem openStep {w a : E} (hw : ClosedAt 0 w) :
    E.plug a 0 (stepRaw w) = E.arr (.ap w a) (.ap w (.succ a)) := by
  simp [stepRaw,E.arr,E.plug,closedUp hw,closedPlug hw a]

theorem invBranchChecked {k Γ q C} (h : TesterGood k Γ q)
    (hk : 1 < k) (hC : Above Γ C) (m : neg (E.invariant q.witness) ∈ C) :
    (invBranch q C).check k C = true := by
  let w := q.witness
  let a := E.p 0 (bound C)
  let raw := invMatrix w
  let rawA := E.plug a 1 raw
  let D := neg (.all 0 rawA)::C
  let b := E.p 0 (bound D)
  let A := E.ap w a
  let B := E.ap w b
  let f := E.arr A B
  let g := E.arr B A
  let eq₀ := E.eq a b
  let I := E.conj f g
  let E₀ := neg (E.arr eq₀ I)::D
  let F := rightF eq₀ I E₀
  have aOK : OK k [] a (.obj 0) := .p (by omega)
  have bOK : OK k [] b (.obj 0) := .p (by omega)
  have wC := closedOfOK (h.witnessOK hk)
  have inst : E.plug b 0 rawA = E.arr eq₀ I := openInv wC (closedOfOK aOK)
  have aboveF : Above Γ F := chain hC
    (chain (more C [neg (.all 0 rawA)])
      (chain (more D [neg (E.arr eq₀ I)]) (rightFAbove eq₀ I E₀)))
  have fC : Above Γ (neg f::F) := chain aboveF (more F [neg f])
  have gC : Above Γ (neg g::F) := chain aboveF (more F [neg g])
  have fline : (Line.hyp a b).check k (neg f::F) = true := by
    simp [F,rightF,Line.check,eq₀]
  have gline : (Line.sym (.hyp a b)).check k (neg g::F) = true := by
    simp [F,rightF,Line.check,eq₀]
  have fw := invariantDirection h fC aOK bOK (m := List.Mem.head _) fline rfl
  have rv := invariantDirection h gC bOK aOK (m := List.Mem.head _) gline rfl
  unfold invBranch
  apply freshChecked m (Nat.le_refl _)
  apply freshChecked (List.Mem.head _) (Nat.le_refl _)
  change Tree.check k (neg (E.plug b 0 rawA) :: D) _ = true
  rw [inst]
  exact StockCanonicalSpec.impF_check (List.Mem.head _)
    (andFChecked (List.Mem.head _) fw rv)

theorem stepDirection {k Γ q a C} (h : TesterGood k Γ q)
    (hC : Above Γ C) (ha : OK k [] a (.obj 0))
    (m : neg (E.arr (.ap q.witness a) (.ap q.witness (.succ a))) ∈ C) :
    (impF (.ap q.witness a) (.ap q.witness (.succ a))
      (enterT q a (rightF (.ap q.witness a) (.ap q.witness (.succ a)) C)
        (fun D => enterF q (.succ a) D (fun F => q.step a F (fun _ => close q (.succ a)))))).check k C = true := by
  let A := E.ap q.witness a
  let B := E.ap q.witness (.succ a)
  let F := rightF A B C
  apply StockCanonicalSpec.impF_check m
  apply enterTChecked h (show pos A ∈ F from List.Mem.tail _ (List.Mem.head _))
  intro D hD hp
  apply enterFChecked h (retain hD _ (show neg B ∈ F from List.Mem.head _))
  intro H hH hn
  apply h.stepOK (chain hC (chain (rightFAbove A B C) (chain hD hH)))
    ha (retain hH _ hp)
  intro J hJ out
  exact closeChecked out (retain hJ _ hn)

theorem indBranchChecked {k Γ q C} (h : TesterGood k Γ q) (hk : 1 < k)
    (hC : Above Γ C) (m : neg (E.induct q.witness) ∈ C) :
    (indBranch q C).check k C = true := by
  let w := q.witness
  let z := E.ap w .zero
  let O := neg z::C
  let D := neg (stepBody w)::C
  let a := E.p 0 (bound D)
  let I := E.arr (.ap w a) (.ap w (.succ a))
  have aOK : OK k [] a (.obj 0) := .p (by omega)
  have zc : (enterF q .zero O (fun F => q.start F (fun _ => close q .zero))).check k O = true := by
    apply enterFChecked h (List.Mem.head _)
    intro F hF negView
    apply h.startOK (chain hC (chain (more C [neg z]) hF))
    intro J hJ out
    exact closeChecked out (retain hJ _ negView)
  have iStep : Above Γ (neg I::D) :=
    chain hC (chain (more C [neg (stepBody w)]) (more D [neg I]))
  have st := stepDirection h iStep aOK (List.Mem.head _)
  have inst : E.plug a 0 (stepRaw w) = I :=
    openStep (closedOfOK (h.witnessOK hk))
  unfold indBranch
  apply andFChecked m zc
  apply freshChecked (List.Mem.head _) (Nat.le_refl _)
  change Tree.check k (neg (E.plug a 0 (stepRaw w)) :: D) _ = true
  rw [inst]
  exact st

theorem guardBranchChecked {k Γ q C} (h : TesterGood k Γ q) (hk : 1 < k)
    (hC : Above Γ C)
    (m : neg (.conj (E.invariant q.witness) (E.induct q.witness)) ∈ C) :
    (guardBranch q C).check k C = true := by
  unfold guardBranch
  apply andFChecked m
  · exact invBranchChecked h hk (chain hC (more C [_])) (List.Mem.head _)
  · exact indBranchChecked h hk (chain hC (more C [_])) (List.Mem.head _)

theorem fromOldChecked {k Γ q C x f}
    (h : TesterGood k Γ q) (hk : 1 < k)
    (hC : Above Γ C) (hx : OK k [] x (.obj 0)) (m : pos (E.number x) ∈ C)
    (cont : Continues k C (q.view x) f) :
    (fromOldNumber x q C f).check k C = true := by
  let w := q.witness
  let G := E.conj (E.invariant w) (E.induct w)
  let A := E.ap w x
  let D := pos (E.arr G A)::C
  have e : E.plug w 0 (testBody x) = E.arr G A :=
    openedTest (closedOfOK (h.witnessOK hk)) (closedOfOK hx)
  have hD : Above C D := more C [pos (E.arr G A)]
  unfold fromOldNumber
  apply allTChecked m (h.witnessOK hk)
  change Tree.check k (pos (E.plug w 0 (testBody x)) :: C) _ = true
  rw [e]
  apply impTChecked (List.Mem.head _)
  · exact guardBranchChecked h hk (chain hC (chain hD (leftAbove G A D)))
      (List.Mem.head _)
  · exact enterTChecked h (List.Mem.head _)
      (continuesLater (chain hD (rightAbove G A D)) cont)

end StockTesterGoodGuards
