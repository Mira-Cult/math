import OriginalSeedRecoder.Transport.ZeroNumPacket
namespace Aperture.PRA.Finite.Expr.Plain
open Bridge Code Rows
open Aperture.PRA.Finite.Printer
open Exec (eqv eqvLit litEq Select eqvHit eqvMiss less lessE eqvE small large leOrLt)
open BoolCode (both either)
open View (numeral num wkScope enter vNumeral nNumeral wkNumeral atNum)
variable {M : Type} [Ops M] [Model M]
open View (arr vArr hArr wkArr nArr hNumeral vAtNum hAtNum nAtNum wkAtNum)
variable {a b d v D g i j n x y z p q r t u w : M}

namespace NumberCert

/-! Structural induction with a **different right environment** at every
multiplication. All four recursive calls are fixed PR maps. The quantifier
over constructor tags in the conclusion below is external only because
the numeric canonicality test first limits the tags to 0 through 4. -/

def under (v d c e D g n : M) :=
  pairN v (pairN d (pairN c (pairN e (pairN D (pairN g n)))))

def packed (x v d c e D g n : M) := pairN x (under v d c e D g n)

def changeRight (u : M) :=
  let x := F (G (F u))
  let y := G (G (F u))
  let v := F (G u)
  let d := F (G (G u))
  let c := F (G (G (G u)))
  let e := F (G (G (G (G u))))
  let D := F (G (G (G (G (G u)))))
  let g := F (G (G (G (G (G (G u))))))
  let n := G (G (G (G (G (G (G u))))))
  packed y v d c (wkScope e) (consN O D) (NumberFold.taller e g x) n

def goal (x v d c e D g n : M) :=
  Clean g → lit 6 ≤ₚ d → Nums c e D g n → Checker.nWf c x ≠ Z → Checker.normN x = x →
  Proves nativeB v d D g (numPacket v e g n x) (numberN v n (width g) x) (numeral (num e x))

def computed (u : M) :=
  let x := F u
  let v := F (G u)
  let d := F (G (G u))
  let c := F (G (G (G u)))
  let e := F (G (G (G (G u))))
  let D := F (G (G (G (G (G u)))))
  let g := F (G (G (G (G (G (G u))))))
  let n := G (G (G (G (G (G (G u))))))
  either (BoolCode.no (tidyN g)) (either (BoolCode.no (BoolCode.le (lit 6) d))
    (either (BoolCode.no (numsN c e D g n)) (either (BoolCode.test (Checker.nWf c x) Z)
      (either (BoolCode.no (BoolCode.test (Checker.normN x) x))
        (provesN nativeB v d D g (numPacket v e g n x) (numberN v n (width g) x)
          (numeral (num e x)))))))

private theorem imp {a b : Prop} : (¬a ∨ b) ↔ (a → b) := by
  constructor
  · rintro (h|h) x
    · exact False.elim (h x)
    · exact h
  · intro h
    by_cases e : a
    · exact .inr (h e)
    · exact .inl e
private theorem impNot {a b : Prop} : (a ∨ b) ↔ (¬a → b) := by
  constructor
  · rintro (h|h) x
    · exact False.elim (x h)
    · exact h
  · intro h
    by_cases e : a
    · exact .inl e
    · exact .inr (h e)

theorem computedIff (x v d c e D g n : M) :
    at1 (computed sym) (packed x v d c e D g n) = O ↔ goal x v d c e D g n := by
  simp only [computed,packed,under,Checker.nWf,Checker.normN,Checker.numM,result,
    omega_quote,fstPair,sndPair]
  simp only [BoolCode.either_iff,BoolCode.no_iff,ne_eq,BoolCode.test_iff,
    cleanIff,BoolCode.le_iff,numsIff,provesIff]
  rw [imp,imp,imp,impNot,imp];rfl

theorem changeE (x v d c e D g n : M) :
    at1 (changeRight sym) (packed x v d c e D g n) =
      packed (G (G x)) v d c (wkScope e) (consN O D) (NumberFold.taller e g (F (G x))) n := by
  simp only [changeRight,packed,under,NumberFold.taller,weak,omega_quote,fstPair,sndPair]

private theorem split (u : M) : ∃ x y, u = pairN x y := ⟨_,_,(pair_decode _).symm⟩

theorem step (x v d c e D g n : M)
    (s : G x <ₚ x → goal (G x) v d c e D g n)
    (l : F (G x) <ₚ x → goal (F (G x)) v d c e D g n)
    (r : G (G x) <ₚ x → goal (G (G x)) v d c e D g n)
    (m : G (G x) <ₚ x → goal (G (G x)) v d c (wkScope e) (consN O D)
      (NumberFold.taller e g (F (G x))) n) : goal x v d c e D g n := by
  intro ok k nu wf can
  obtain ⟨t,h,rfl⟩ := split x
  obtain ⟨j,b,rfl,hd⟩ := (Checker.numCanonical ..).mp can
  simp only [sndPair] at s l r m
  have ct : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
  rcases ct with rfl | rfl | rfl | rfl | rfl
  · rw [show (lit 0:M) = Z from rfl,NumberFold.var,NumberPrint.var]
    exact (nu.2 h ((Checker.wfVar ..).mp wf).2).2.get
  · rw [show (lit 1:M) = O from rfl,NumberFold.zero,NumberPrint.zero,View.numZero]
    exact zProves ok (smallArg (by decide) k)
  · rw [Checker.wfSucc] at wf
    rw [NumberFold.succ,NumberPrint.succ,View.numSucc]
    exact riseT ok (smallArg (by decide) k) (nu.numeric wf)
      (s (Checker.positiveData twoPositive _) ok k nu wf hd)
  · have z := Checker.positiveData (Checker.rootPositive (show 1 ≤ 3 by decide)) h
    have p := Exec.ltLit (M:=M) (show 2 < 3 by decide)
    have hy := (Checker.wfOp p c (F h) (G h)).mp (by rw [pair_decode];exact wf)
    have hc : Checker.normN (F h) = F h ∧ Checker.normN (G h) = G h := by
      apply pairEq.mp
      rw [pair_decode]
      exact hd
    have q := l (leTrans (leSucc (Printer.fieldL _)) z) ok k nu hy.1 hc.1
    have y := r (leTrans (leSucc (Printer.fieldR _)) z) ok k nu hy.2 hc.2
    rw [NumberFold.plus,NumberPrint.plus,View.numPair p,View.mix,eqvHit _ _ rfl]
    exact plusT ok (smallArg (by decide) k) (nu.numeric hy.1) (nu.numeric hy.2) q y
  · have z := Checker.positiveData (Checker.rootPositive (show 1 ≤ 4 by decide)) h
    have p := Exec.ltLit (M:=M) (show 2 < 4 by decide)
    have hy := (Checker.wfOp p c (F h) (G h)).mp (by rw [pair_decode];exact wf)
    have hc : Checker.normN (F h) = F h ∧ Checker.normN (G h) = G h := by
      apply pairEq.mp
      rw [pair_decode]
      exact hd
    have q := l (leTrans (leSucc (Printer.fieldL _)) z) ok k nu hy.1 hc.1
    have b := nu.numeric hy.1
    have w := ok.next (goodNumber b.normal).weaker
    have y := m (leTrans (leSucc (Printer.fieldR _)) z) w k (nu.step _) hy.2 hc.2
    rw [← View.wkNum,NumberFold.taller,widthCons,weakLength] at y
    rw [NumberFold.times,NumberPrint.times,View.numPair p,View.mix,eqvMiss _ _ (ltNe (Exec.ltLit (show 3 < 4 by decide))).symm]
    exact timesT ok (smallArg (by decide) k) (nu.numeric hy.1) (nu.numeric hy.2) q y

def requests : List (PR 1) :=
  [pairN (G (F sym)) (G sym),pairN (F (G (F sym))) (G sym),
   pairN (G (G (F sym))) (G sym),changeRight sym]

theorem checked (u : M) : at1 (computed sym) u = O := by
  apply treeInduction (F sym) _ requests _ u
  intro row ih
  obtain ⟨x,z,rfl⟩ := split row
  obtain ⟨v,z,rfl⟩ := split z
  obtain ⟨d,z,rfl⟩ := split z
  obtain ⟨c,z,rfl⟩ := split z
  obtain ⟨e,z,rfl⟩ := split z
  obtain ⟨D,z,rfl⟩ := split z
  obtain ⟨g,n,rfl⟩ := split z
  let q := packed x v d c e D g n
  change at1 (computed sym) (packed x v d c e D g n) = O
  rw [computedIff]
  have sub {y e' D' g' : M} (f : PR 1) (hit : f ∈ requests)
      (a : at1 f q = packed y v d c e' D' g' n) (small : y <ₚ x) :
      goal y v d c e' D' g' n := by
    have H := ih _ hit
    change at1 (F sym) (at1 f q) <ₚ at1 (F sym) q → at1 (computed sym) (at1 f q) = O at H
    rw [a,computedIff] at H
    apply H
    simp only [q,packed,omega_quote,fstPair]
    exact small
  apply step
  · exact sub (pairN (G (F sym)) (G sym)) (by simp [requests])
      (by simp only [q,packed,omega_quote,fstPair,sndPair])
  · exact sub (pairN (F (G (F sym))) (G sym)) (by simp [requests])
      (by simp only [q,packed,omega_quote,fstPair,sndPair])
  · exact sub (pairN (G (G (F sym))) (G sym)) (by simp [requests])
      (by simp only [q,packed,omega_quote,fstPair,sndPair])
  · exact sub (changeRight sym) (by simp [requests]) (changeE ..)

end NumberCert

theorem numberT {c e : M} (ok : Clean g) (k : lit 6 ≤ₚ d)
    (nums : Nums c e D g n) (wf : Checker.nWf c x ≠ Z) (can : Checker.normN x = x) :
    Proves nativeB v d D g (numPacket v e g n x) (numberN v n (width g) x) (numeral (num e x)) :=
  (NumberCert.computedIff ..).mp (NumberCert.checked _) ok k nums wf can

#print axioms NumberCert.step
#print axioms numberT
end Aperture.PRA.Finite.Expr.Plain
