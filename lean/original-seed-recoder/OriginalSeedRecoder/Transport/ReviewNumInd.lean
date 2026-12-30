import OriginalSeedRecoder.Transport.ReviewCanonNum

/-! Arithmetic-term induction with a QF payload. The induction is total
    even when a malformed number term has a nonstandard operation tag. -/
namespace Aperture.PRA.Finite.Checker
open Aperture.Bridge Aperture.Code
open Aperture.Graded.PrimitiveDescent
open DescentReview (zo)
open Printer
variable {M : Type} [Ops M] [Model M]
open DescentReview Aperture.Graded.PrimitiveDescent.Walk
open Exec (leOrLt)

def numTerm (r : Q.NumFold) {a b : M → M} (x : Num a) (y : Num b) :
    Num fun u => numM r (a u) (b u) := by
  refine ⟨r.read x.code y.code,?_⟩
  intro u
  rw [at1,readNumE]
  change numM r (at1 x.code u) (at1 y.code u) = _
  rw [x.eval,y.eval]

def hasTerm {a b c : M → M} (x : Num a) (y : Num b) (z : Num c) :
    Num fun u => hasM (a u) (b u) (c u) := by
  refine ⟨Q.has x.code y.code z.code,?_⟩
  intro u;rw [at1,hasE]
  change hasM (at1 x.code u) (at1 y.code u) (at1 z.code u) = _
  rw [x.eval,y.eval,z.eval]

def depthTerm {a b : M → M} (x : Num a) (y : Num b) :
    Num fun u => depth (a u) (b u) := slotT y x.snd

def contextTest {a : M → M} (x : Num a) : Test fun u => ContextOK (a u) :=
  Test.eq (widthT x.snd) x.fst

theorem byNumber (p : M → M → Prop)
    (test : Test fun u => p (F u) (G u))
    (var : ∀ d a, p (pairN Z d) a)
    (zero : ∀ d a, p (pairN O d) a)
    (succ : ∀ d a, p d a → p (pairN (lit 2) d) a)
    (binary : ∀ t d a, lit 2 <ₚ t → p (F d) a → p (G d) a → p (pairN t d) a)
    (x a : M) : p x a := by
  let d := (Num.arg (M:=M)).fst.snd
  let n := d.pairCode Num.arg.snd
  let l := d.fst.pairCode Num.arg.snd
  let r := d.snd.pairCode Num.arg.snd
  have all : ∀ v : M, at1 test.code v = O := by
    apply treeInduction first _ [n.code,l.code,r.code]
    intro v ih
    rw [test.eval]
    have child {f g : M → M} (t : Num fun u => pairN (f u) (g u))
        (hit : t.code ∈ [n.code,l.code,r.code]) (lt : f v <ₚ F v) : p (f v) (g v) := by
      have h := ih _ hit
      rw [t.eval,fE,fstPair,fE,test.eval,fstPair,sndPair] at h
      exact h lt
    obtain ⟨t,u,e⟩ : ∃ t u, F v = pairN t u := ⟨_,_,(pair_decode _).symm⟩
    rw [e]
    rcases leOrLt t (lit 2) with b|b
    · obtain ⟨j,k,rfl⟩ := bounded b
      have vj : j = 0 ∨ j = 1 ∨ j = 2 := by omega
      rcases vj with rfl|rfl|rfl
      · exact var _ _
      · exact zero _ _
      · have z := child n (by simp) (by rw [e,sndPair];exact positiveData twoPositive _)
        rw [e,sndPair] at z;exact succ _ _ z
    · have z := positiveData (t:=t) (fun h => noSuccZ _ (h ▸ b)) u
      have w := child l (by simp) (by rw [e,sndPair];exact leTrans (leSucc (fieldL _)) z)
      have j := child r (by simp) (by rw [e,sndPair];exact leTrans (leSucc (fieldR _)) z)
      rw [e,sndPair] at w j
      exact binary _ _ _ b w j
  have out := (test.eval _).mp (all (pairN x a))
  rw [fstPair,sndPair] at out
  exact out

#print axioms byNumber
end Aperture.PRA.Finite.Checker
