import OriginalSeedRecoder.Transport.ReviewQuant
import OriginalSeedRecoder.Transport.ReviewSchemas
import OriginalSeedRecoder.Transport.ReviewSub
import OriginalSeedRecoder.Transport.ReviewStructural
import OriginalSeedRecoder.Transport.ReviewFocus
import OriginalSeedRecoder.Transport.ReviewLogical
import OriginalSeedRecoder.Transport.ReviewLists
import StockProvability.Numerals

/-! Small reusable data-valued constructors for actual raw checked
source sequents in arbitrary arithmetic models. -/
namespace StockProvability.RawProofTools
open Aperture.Bridge Aperture.Code Aperture.PRA
open Aperture.PRA.Finite Aperture.PRA.Finite.Checker Aperture.PRA.Finite.Printer
open StockProvability.Numerals
open DescentReview
variable {M : Type} [Ops M] [Model M]

structure Checked (c ant suc : M) where
  code : M
  canonical : recognized code
  checked : infer c code=S (pairN ant suc)

def single (a : M) := consN a Z

abbrev Proves (c a : M) := Nonempty (Checked c Z (single a))

def id (c a : M) (can : normF a=a) (wf : wfM c a≠Z) : Checked c (single a) (single a) where
  code := nodeN (lit 1) a Z Z
  canonical := by
    rw [shape (t:=1) (by decide) (by decide),ite_eq_right (by decide),ite_eq_right (by decide)]
    exact ⟨can,rfl,rfl⟩
  checked := (rule1 ..).mpr ⟨wf,rfl⟩

def wkRight {c ant suc : M} (a : M) (can : normF a=a) (wf : wfM c a≠Z)
    (p : Checked c ant suc) : Checked c ant (consN a suc) where
  code := nodeN (lit 4) a p.code Z
  canonical := by
    rw [shape (t:=4) (by decide) (by decide),ite_eq_left (by decide),ite_eq_right (by decide)]
    exact ⟨can,p.canonical,rfl⟩
  checked := by
    apply (rule4 ..).mpr
    simp only [p.checked,L,R,predS,fstPair,sndPair]
    exact ⟨wf,Equations.nz _,trivial⟩

def appendRight {c a : M} (b : M) (can : normF b=b) (wf : wfM c b≠Z)
    (p : Checked c Z (single a)) : Checked c Z (consN a (single b)) := by
  let q := wkRight b can wf p
  refine ⟨nodeN (lit 8) O q.code Z,?_,?_⟩
  · rw [shape (t:=8) (by decide) (by decide),ite_eq_left (by decide),ite_eq_right (by decide)]
    exact ⟨rfl,q.canonical,rfl⟩
  · apply (rule8 ..).mpr
    rw [q.checked]
    simp only [L,R,predS,fstPair,sndPair,headCons,tailCons,single,countCons,countNil]
    refine ⟨Equations.nz _,Equations.nz _,leR _,?_⟩
    rw [insertM,O,updateS,updateZ,Aperture.PRA.Finite.Checker.base,condS,predS]

def cut {c ant suc : M} (a : M) (can : normF a=a) (wf : wfM c a≠Z)
    (p : Checked c ant (consN a suc)) (q : Checked c (consN a ant) suc) :
    Checked c ant suc where
  code := nodeN (lit 9) a p.code q.code
  canonical := by
    rw [shape (t:=9) (by decide) (by decide),ite_eq_left (by decide),ite_eq_left (by decide)]
    exact ⟨can,p.canonical,q.canonical⟩
  checked := by
    apply (rule9 ..).mpr
    simp only [p.checked,q.checked,L,R,predS,fstPair,sndPair,headCons,tailCons]
    exact ⟨wf,Equations.nz _,Equations.nz _,Equations.nz _,Equations.nz _,trivial,trivial,trivial,trivial,trivial⟩

def andRight {c ant suc a b : M}
    (p : Checked c ant (consN a suc)) (q : Checked c ant (consN b suc)) :
    Checked c ant (consN (bin 5 a b) suc) where
  code := nodeN (lit 16) Z p.code q.code
  canonical := by
    rw [shape (t:=16) (by decide) (by decide),ite_eq_left (by decide),ite_eq_left (by decide)]
    exact ⟨rfl,p.canonical,q.canonical⟩
  checked := by
    apply (rule16 ..).mpr
    simp only [p.checked,q.checked,L,R,predS,fstPair,sndPair,headCons,tailCons]
    exact ⟨Equations.nz _,Equations.nz _,Equations.nz _,Equations.nz _,trivial,trivial,trivial⟩

def allLeft {c ant suc : M} (a w : M) (canA : normF a=a) (canW : normT w=w)
    (sort : Z <ₚ F c) (wfA : wfM (pushM c Z) a≠Z) (wfW : hasM c Z w≠Z)
    (p : Checked c (consN (substM Z Z w a) ant) suc) :
    Checked c (consN (bin 7 Z a) ant) suc where
  code := nodeN (lit 20) (pairN Z (pairN a w)) p.code Z
  canonical := by
    rw [shape (t:=20) (by decide) (by decide),ite_eq_left (by decide),ite_eq_right (by decide)]
    refine ⟨?_,p.canonical,rfl⟩
    simp only [dataN,fstPair,sndPair,canA,canW]
  checked := by
    apply (rule20 ..).mpr
    simp only [p.checked,L,R,predS,fstPair,sndPair,headCons,tailCons]
    exact ⟨⟨⟨sort,wfA⟩,wfW⟩,Equations.nz _,Equations.nz _,trivial,trivial⟩

def exRight {c ant suc : M} (a w : M) (canA : normF a=a) (canW : normT w=w)
    (sort : Z <ₚ F c) (wfA : wfM (pushM c Z) a≠Z) (wfW : hasM c Z w≠Z)
    (p : Checked c ant (consN (substM Z Z w a) suc)) :
    Checked c ant (consN (bin 8 Z a) suc) where
  code := nodeN (lit 22) (pairN Z (pairN a w)) p.code Z
  canonical := by
    rw [shape (t:=22) (by decide) (by decide),ite_eq_left (by decide),ite_eq_right (by decide)]
    refine ⟨?_,p.canonical,rfl⟩
    simp only [dataN,fstPair,sndPair,canA,canW]
  checked := by
    apply (rule22 ..).mpr
    simp only [p.checked,L,R,predS,fstPair,sndPair,headCons,tailCons]
    exact ⟨⟨⟨sort,wfA⟩,wfW⟩,Equations.nz _,Equations.nz _,trivial,trivial⟩

/-- Universal instantiation at an arbitrary internal numeral. The
canonicality of the substituted body is deliberately an explicit
argument of this generic constructor. -/
def instNum {c a : M} (n : M) (hc : ContextOK c) (sort : Z <ₚ F c)
    (canA : normF a=a) (wfA : wfM (pushM c Z) a≠Z)
    (canAll : normF (bin 7 Z a)=bin 7 Z a) (wfAll : wfM c (bin 7 Z a)≠Z)
    (canSub : normF (substM Z Z (pairN Z (quote n)) a)=substM Z Z (pairN Z (quote n)) a)
    (p : Checked c Z (single (bin 7 Z a))) :
    Checked c Z (single (substM Z Z (pairN Z (quote n)) a)) := by
  let w := pairN Z (quote n)
  let b := substM Z Z w a
  have wfW := termWf c n sort
  have wfB := instantiate hc wfW wfA
  let q := allLeft a w canA (termCanonical n) sort wfA wfW (id c b canSub wfB)
  exact cut (bin 7 Z a) canAll wfAll (appendRight b canSub wfB p) q

def eqRefl (c t : M) (can : normT t=t) (sort : Z <ₚ F c)
    (wf : hasM c Z t≠Z) : Checked c Z (single (equality Z t t)) where
  code := nodeN (lit 27) (pairN Z t) Z Z
  canonical := by
    rw [shape (t:=27) (by decide) (by decide),ite_eq_right (by decide),ite_eq_right (by decide)]
    refine ⟨?_,rfl,rfl⟩
    simp only [dataN,fstPair,sndPair,can]
  checked := by
    apply (rule27 ..).mpr
    simp only [fstPair,sndPair,single]
    exact ⟨⟨sort,wf⟩,trivial⟩

#print axioms instNum
#print axioms andRight
#print axioms exRight
#print axioms eqRefl
end StockProvability.RawProofTools
