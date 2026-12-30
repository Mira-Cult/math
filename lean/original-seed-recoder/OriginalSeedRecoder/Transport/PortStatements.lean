import OriginalSeedRecoder.Transport.NativeEndpoint
import OriginalSeedRecoder.Transport.PortInputs

/-! The two-variable PRA targets use only stock proof checking, the public comparison and literal step programs. Variable 0 is the proof, variable 1 the index. -/
namespace Aperture.PRA.Finite.Expr.Native
open Bridge Code Graded Graded.PrimitiveDescent DescentReview Object
open Aperture.PRA.Finite.Checker.Adapter
open Aperture.Levels.Widths (bare)
open Joint (yes readYes)
variable {M : Type} [Ops M] [Model M]

def bareMatrix (g : Nat) (q : PR 1) (f : PR 2) :=
  let n := Tm.var 1
  Fm.imp (yes (.one q (.var 0)))
    (yes (.two (bare g) (.two f n.succ (.var 0)) (.two f n (.var 0))))

def bothMatrix (q k : PR 1) (f w : PR 2) :=
  let n := Tm.var 1
  Fm.imp (yes (.one q (.var 0)))
    (.conj (yes (.three Encoded.cmp (.one k (.var 0))
        (.two f n.succ (.var 0)) (.two f n (.var 0))))
      (yes (.two Wide.literal (.two w n.succ (.var 0)) (.two w n (.var 0)))))

def PairStep (k : M) (f w : PR 2) (p n : M) :=
  at3 Encoded.cmp k (at2 f (S n) p) (at2 f n p) = O ∧
  at2 Wide.literal (at2 w (S n) p) (at2 w n p) = O

omit [Model M] in
theorem readBare (g : Nat) (q : PR 1) (f : PR 2) (ν : Nat → M) :
    (bareMatrix g q f).holds ν ↔
      (at1 q (ν 0) = O →
        at2 (bare g) (at2 f (S (ν 1)) (ν 0)) (at2 f (ν 1) (ν 0)) = O) := by
  simp only [bareMatrix,Fm.holds,readYes,Tm.valOne,Tm.valTwo,Tm.valSucc,Tm.val]

omit [Model M] in
theorem readBoth (q k : PR 1) (f w : PR 2) (ν : Nat → M) :
    (bothMatrix q k f w).holds ν ↔
      (at1 q (ν 0) = O → PairStep (at1 k (ν 0)) f w (ν 0) (ν 1)) := by
  simp only [bothMatrix,PairStep,Fm.holdsConj,Fm.holds,readYes,Tm.valOne,Tm.valTwo,Tm.valThree,
    Tm.valSucc,Tm.val]

theorem readPacked (h : Derives Object.plain [] matrix) (p n : M) (hp : at1 Q.uniform p = O) :
    PairStep (F p) localChain wideChain p n := by
  let t := Data.Passage.package Q.uniform Walk.buildCode .zero .zero
  let ν := extend p (extend n (fun _ => Z))
  have z := sound h (M:=M) (fun _ a => False.elim a) ν (by intro q h;cases h)
  have r := (t.joint.readConclusion ν).mp z
  exact r hp

theorem viaAt (b r : E) (p : M) : at1 (Walk.via b r) p = at1 b (at1 r p) := by
  rw [at1,Printer.viaN]; rfl

theorem bareOfPair {q k : PR 1} {f w : PR 2} (h : Derives Object.plain [] (bothMatrix q k f w))
    (g : Nat) (hk : ∀ {T : Type} [Ops T] [Model T] (p : T), at1 k p = lit g) :
    Derives Object.plain [] (bareMatrix g q f) := by
  apply complete
  intro T o m a ν u
  rw [readBare]
  intro e
  have z := ((readBoth q k f w ν).mp (sound h a ν u) e).1
  rw [hk,Specialize.same] at z
  exact z

theorem reindex {f w : PR 2} (s : Z3Source.Seq)
    (h : Derives Object.plain [] (bothMatrix (Q.uniformFor s) first f w)) (k : PR 1) :
    Derives Object.plain [] (bothMatrix (Q.accepts k Walk.arg s) k
      (Encoded.compose f (entryAt k)) (Encoded.compose w (entryAt k))) := by
  apply complete
  intro T o m a ν u
  rw [readBoth]
  intro e
  let p := at1 (entryAt k) (ν 0)
  let ρ := extend p (extend (ν 1) (fun _ => Z))
  have z := (readBoth (Q.uniformFor s) first f w ρ).mp (sound h a ρ (by intro r t;cases t))
  have hp : at1 (Q.uniformFor s) p = O := (pairAccept _ _ _).mp e
  have y : PairStep (F p) f w p (ν 1) := z hp
  have k0 : F p = at1 k (ν 0) := by unfold p;rw [entryEval,fstPair]
  rw [k0] at y
  simp only [PairStep,composed]
  exact y

theorem pairedBy (h : Derives Object.plain [] matrix) :
    Derives Object.plain [] (bothMatrix Q.uniform first localChain wideChain) := by
  apply complete
  intro T o m a ν u
  rw [readBoth]
  exact readPacked h _ _

theorem reindexVia {b : PR 1} (s : Z3Source.Seq)
    (h : Derives Object.plain [] (bothMatrix (Q.uniformFor s) first
       (Encoded.compose Encoded.fixed b) (Encoded.compose Encoded.allGrades b))) (k : PR 1) :
    Derives Object.plain [] (bothMatrix (Q.accepts k Walk.arg s) k
      (Encoded.compose Encoded.fixed (Walk.via b (entryAt k)))
      (Encoded.compose Encoded.allGrades (Walk.via b (entryAt k)))) := by
  have l := reindex s h k
  apply complete
  intro T o m a ν u
  have r := (readBoth _ _ _ _ _).mp (sound l a ν u)
  rw [readBoth]
  simp only [PairStep,composed,viaAt] at r ⊢
  exact r

theorem fixedBy {f w : PR 2} (s : Z3Source.Seq)
    (h : Derives Object.plain [] (bothMatrix (Q.uniformFor s) first f w)) (g : Nat) :
    Derives Object.plain [] (bareMatrix g (Q.accepts (constant g) Walk.arg s)
      (Encoded.compose f (entryAt (constant g)))) :=
  bareOfPair (reindex s h (constant g)) g (fun _ => constE ..)

#print axioms readPacked
#print axioms reindex
end Aperture.PRA.Finite.Expr.Native
