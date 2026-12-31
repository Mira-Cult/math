import OrdinalAnalysisAdaptersGoodsteinMathlib436.NativeGoodsteinMarkers

set_option autoImplicit false
set_option warningAsError true
namespace OrdinalProperties.Goodstein.Model
open Aperture Bridge Code
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open scoped Aperture.PRA.Packed
open Aperture.PRA.Packed.Parametric
open BeeperPA.Ordinal.Coding.Model
variable {M:Type} [Ops M] [Aperture.PRA.Model M]

def repeatM (k e r:M):=at2 repeatProgram k (pairN e r)
def foldDigitM (k b n tab:M):=at2 foldDigitProgram k (pairN b (pairN n tab))
def readoutM (b n:M):=at2 readoutProgram n b
def markerM (n i:M):=at2 markerProgram n i

theorem repeatZero (e r:M):repeatM Z e r=r:=by
  unfold repeatM at2 repeatProgram
  rw [Equations.recZ,oneE,Equations.proj]
  exact sndPair _ _

theorem repeatSucc (k e r:M):repeatM (S k) e r=consN e (repeatM k e r):=by
  unfold repeatM at2 repeatProgram
  rw [Equations.recS,incE,pairE,oneE,Equations.proj,Equations.proj]
  change S (pairN (F (pairN e r)) _) = _
  rw [fstPair];rfl

theorem foldDigitZero (b n tab:M):foldDigitM Z b n tab=Z:=by
  unfold foldDigitM at2 foldDigitProgram;rw [Equations.recZ,Equations.zero]

theorem foldDigitSucc (k b n tab:M) :
    foldDigitM (S k) b n tab=repeatM (digitM b n k) (slot (P n⊖ₚ k) tab) (foldDigitM k b n tab) := by
  unfold foldDigitM at2 foldDigitProgram
  rw [Equations.recS]
  unfold foldDigitStep
  rw [twoE,threeEActual,pairE,lookupPrevM]
  simp only [oneE,Equations.proj]
  change repeatM (digitM (F (pairN b (pairN n tab))) (F (G (pairN b (pairN n tab)))) k)
    (slot (P (F (G (pairN b (pairN n tab))))⊖ₚ k) (G (G (pairN b (pairN n tab)))))
    (foldDigitM k b n tab)=_
  simp only [fstPair,sndPair]
  rfl

theorem readoutEqModel (b n:M):readoutM b n=foldDigitM n b n (tableM readoutStep b n):=by
  unfold readoutM readoutProgram
  change courseM readoutStep b n=_
  rw [courseEq]
  unfold at3 readoutStep foldDigitM
  rw [twoE,Equations.proj,pairE,pairE,Equations.proj,Equations.proj,Equations.proj]
  rfl

theorem readoutFoldTerm (b n k:M)(h:k<ₚn) :
    foldDigitM (S k) b n (tableM readoutStep b n)=
      repeatM (digitM b n k) (readoutM b k) (foldDigitM k b n (tableM readoutStep b n)):=by
  rw [foldDigitSucc,previousCorrect readoutStep _ _ _ h]
  rfl

theorem markerEq (n i:M):markerM n i=readoutM (S (S n)⊕ₚi) (runM n i):=by
  unfold markerM at2 markerProgram
  rw [twoE,twoE,addE,incE,incE]
  simp only [Equations.proj]
  rfl

#print axioms readoutFoldTerm
#print axioms markerEq
end OrdinalProperties.Goodstein.Model
