import OperationalCommon.WOGround.StockSponsorLiveWOGround


/-!
**Search terms** · witness-producing terminal edit, specialize the actual three
number binders of failure, equality of graph records, no fresh guesses.
-/
namespace StockSponsor.Live.WOEditor
open Z3Source Aperture
open Aperture.Bridge (PR test)

open Names (numeral fill)
open Z3Source.Diagram

variable {k : Nat}

def firstBody (p : PR 2) : Fm := .ex .nat (.ex .nat (matrix p))
def secondBody (p : PR 2) (n : Nat) : Fm :=
  fill 1 ((numeral n).lift 0) (.ex .nat (matrix p))
def thirdBody (p : PR 2) (n x : Nat) : Fm :=
  fill 1 ((numeral x).lift 0) (fill 2 (((numeral n).lift 0).lift 0) (matrix p))

theorem instantiate (p : PR 2) (n x y : Nat) :
    (thirdBody p n x).subst .nat 0 (.num (numeral y)) =
      .and (entry n x) (.and (entry (n+1) y) (negated p x y)) := by
  have l := Names.link p 0 (numeral n) (numeral x) (numeral y)
  have e : Names.assign 0 0 (Formula.formula p) = Formula.formula p :=
    Names.assignRep _ _ _ _ _
  rw [e] at l
  have a : (NumTm.subst 0 (numeral y) (NumTm.subst 1 ((numeral x).lift 0)
      (((numeral n).lift 0).lift 0))) = numeral n :=
    (congrArg (NumTm.subst 0 (numeral y)) (Names.strip2 _ _)).trans (Names.strip _ _)
  have b : NumTm.subst 0 (numeral y) ((numeral x).lift 0) = numeral x := Names.strip _ _
  let i := NumTm.subst 0 (numeral y) (NumTm.subst 1 ((numeral x).lift 0)
    (((numeral n).lift 0).lift 0))
  let j := NumTm.subst 0 (numeral y) ((numeral x).lift 0)
  change (Fm.and (Bridge.graph i j) (.and (Bridge.graph (.succ i) (numeral y))
    (.neg (fill 0 (numeral y) (fill 1 ((numeral x).lift 0)
      (fill 2 (((numeral n).lift 0).lift 0) (Formula.formula p))))))) = _
  unfold i j
  rw [a,b,l]
  rfl

def point (n x y : Nat) : List Fm := [entry (n+1) y,packet,entry n x]

def certify (n x y : Nat) (q : Pf) : Pf :=
  let now := entry (n+1) y
  let old := entry n x
  .andR (.wkL now (.wkL packet (.id old))) (.andR
    (.unfocusL 1 (.wkL packet (.unfocusL 1 (.wkL old (.id now)))))
    (.wkL now (.wkL packet (.wkL old q))))

def close (p : PR 2) (n x y : Nat) (q : Pf) : Pf :=
  .exR .nat (firstBody p) (.num (numeral n))
    (.exR .nat (secondBody p n) (.num (numeral x))
    (.exR .nat (thirdBody p n x) (.num (numeral y)) (certify n x y q)))

theorem certifyOK (g : 2 ≤ k) (p : PR 2) (n x y : Nat) {q : Pf}
    (h : infer (Ctx.empty k) q = some ⟨[],[negated p x y]⟩) :
    infer (context k) (certify n x y q) = some ⟨point n x y,
      [.and (entry n x) (.and (entry (n+1) y) (negated p x y))]⟩ := by
  have a : infer (context k) q = some ⟨[],[negated p x y]⟩ :=
    Room.grow (Room.empty .real) h
  simp only [certify,point,infer,entryOK g,packetOK g,a,insertAt?,Option.map_some,
    decide_true,Bool.and_self,↓reduceIte]

theorem emit (g : 2 ≤ k) (a : Fm) (n : Nat) {q : Pf} {xs : List Fm}
    (w : (Fm.ex .nat a).wf (context k) = true)
    (h : infer (context k) q = some ⟨xs,[a.subst .nat 0 (.num (numeral n))]⟩) :
    infer (context k) (.exR .nat a (.num (numeral n)) q) =
      some ⟨xs,[.ex .nat a]⟩ := by
  simp only [Fm.wf,Bool.and_eq_true] at w
  simp only [infer,w.1,w.2,witnessOK g,h,Bool.and_self,↓reduceIte]

theorem instanceOK (g : 2 ≤ k) {a : Fm} (n : Nat)
    (w : (Fm.ex .nat a).wf (context k) = true) :
    (a.subst .nat 0 (.num (numeral n))).wf (context k) = true := by
  simp only [Fm.wf,Bool.and_eq_true] at w
  exact sub_fm w.2 w.1 (witnessOK g n) (Nat.zero_le _)

theorem closeOK (g : 2 ≤ k) (p : PR 2) (n x y : Nat) {q : Pf}
    (h : infer (Ctx.empty k) q = some ⟨[],[negated p x y]⟩) :
    infer (context k) (close p n x y q) = some ⟨point n x y,[output p]⟩ := by
  have a : (Fm.ex .nat (firstBody p)).wf (context k) = true := (scope g p).2
  have b : (Fm.ex .nat (secondBody p n)).wf (context k) = true := instanceOK g n a
  have c : (Fm.ex .nat (thirdBody p n x)).wf (context k) = true := instanceOK g x b
  exact emit g _ n a (emit g _ x b (emit g _ y c (by
    rw [instantiate]
    exact certifyOK g p n x y h)))

theorem terminal (g : 2 ≤ k) (p : PR 2) (n x y : Nat) (h : test p y x ≠ 1) :
    ∃ q : Pf, infer (context k) (close p n x y q) = some ⟨point n x y,[output p]⟩ := by
  obtain ⟨q,hq⟩ := ground g p x y h
  exact ⟨q,closeOK g p n x y hq⟩

end StockSponsor.Live.WOEditor
