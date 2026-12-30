import OriginalSeedRecoder.Transport.ReviewTermTransport

/-! Weakening of raw formulas in arbitrary arithmetic models. There is
    no stock-formula hypothesis; the well-formedness bit suffices. -/
namespace Aperture.PRA.Finite.Checker
open Aperture.Bridge Aperture.Code
open Aperture.Graded.PrimitiveDescent
open DescentReview (zo)
open Printer
variable {M : Type} [Ops M] [Model M]
open DescentReview Aperture.Graded.PrimitiveDescent.Walk
open Exec (eqvHit eqvMiss)

def wfTest {a b : M → M} (x : Num a) (y : Num b) : Test fun u => wfM (a u) (b u) ≠ Z :=
  Test.ne (readTerm Q.wfF x y).snd Num.zero

def underTerm {a b c : M → M} (s : Num a) (k : Num b) (t : Num c) :
    Num fun u => underM (a u) (b u) (c u) := eqvTerm s t k.succ k

theorem wfPairM {t : M} (h : t <ₚ lit 3) (e : t ≠ Z) (c u x y : M) :
    wfM c (pairN t (pairN u (pairN x y))) ≠ Z ↔
      (slotType t u <ₚ F c ∧ hasM c u x ≠ Z) ∧ hasM c (slotType t u) y ≠ Z := by
  rw [wfAtom h,fstPair,sndPair,fstPair,sndPair,atomCheck,condNZ e,andNZ,andNZ,atNZ]

theorem wfFalseM (c d : M) : wfM c (pairN Z d) = O := by
  rw [wfAtom (show Z <ₚ lit 3 from Exec.ltLit (show 0 < 3 by decide)),atomCheck,condZ]

theorem liftFalseM (s k d : M) : liftM s k (pairN Z d) = pairN Z d := by
  rw [liftM,readLeaf _ (t:=Z) (Exec.ltLit (show 0 < 3 by decide))]
  simp only [Q.liftF,Q.change,at1,pra_eval]

def LiftWf (x c s k : M) := ContextOK c → wfM c x ≠ Z → wfM (pushM c s) (liftM s k x) ≠ Z
def shiftLift (u a : M) :=
  pairN (pushM (F a) u) (pairN (F (G a)) (underM (F (G a)) (G (G a)) u))

def liftTest : Test (M:=M) fun v => LiftWf (F v) (F (G v)) (F (G (G v))) (G (G (G v))) :=
  let x := (Num.arg (M:=M)).fst
  let c := Num.arg.snd.fst
  let s := Num.arg.snd.snd.fst
  let a := Num.arg.snd.snd
  (contextTest c).imp ((wfTest c x).imp (wfTest (pushTerm c s) (readTerm Q.liftF (a.fst.pairCode a.snd) x)))

def shiftLiftT : Num (M:=M) fun v => shiftLift (F (G (F v))) (G v) :=
  let u := (Num.arg (M:=M)).fst.snd.fst
  let c := Num.arg.snd.fst
  let s := Num.arg.snd.snd.fst
  let k := Num.arg.snd.snd.snd
  (pushTerm c u).pairCode (s.pairCode (underTerm s k u))

theorem liftWf (s k : M) {c x : M} (hc : ContextOK c) (h : wfM c x ≠ Z) :
    wfM (pushM c s) (liftM s k x) ≠ Z := by
  have j := byForm (fun x e : M => LiftWf x (F e) (F (G e)) (G (G e)))
    liftTest shiftLift shiftLiftT
    (by
      intro t d e b m r
      by_cases nz : t = Z
      · rw [nz,liftFalseM,wfFalseM];exact Equations.nz _
      obtain ⟨u,v,rfl⟩ : ∃ u v, d = pairN u v := ⟨_,_,(pair_decode _).symm⟩
      rw [←pair_decode v,wfPairM b nz] at r
      rw [←pair_decode v,liftAtomM b nz,wfPairM b nz,ctxWidth]
      exact ⟨⟨r.1.1,liftHas _ _ m r.1.2⟩,liftHas _ _ m r.2⟩)
    (by intro d e ih m r;rw [wfNeg] at r;rw [liftNegM,wfNeg];exact ih m r)
    (by
      intro t d e a b l r m w;rw [←pair_decode d,wfBinary a b] at w
      rw [←pair_decode d,liftPairM a b,wfBinary a b]
      exact ⟨l m w.1,r m w.2⟩)
    (by
      intro t d e b ih m w
      simp only [shiftLift,fstPair,sndPair] at ih
      rw [←pair_decode d,wfQuant b] at w
      rw [←pair_decode d,liftQuantM b,wfQuant b,ctxWidth,pushComm m]
      exact ⟨w.1,ih (ctxOK m _) w.2⟩)
    x (pairN c (pairN s k))
  rw [fstPair,sndPair,fstPair,sndPair] at j
  exact j hc h

#print axioms liftWf
end Aperture.PRA.Finite.Checker
