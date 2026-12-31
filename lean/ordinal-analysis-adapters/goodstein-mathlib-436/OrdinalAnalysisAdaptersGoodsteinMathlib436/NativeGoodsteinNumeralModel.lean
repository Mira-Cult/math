import OrdinalAnalysisAdaptersGoodsteinMathlib436.NativeGoodsteinNumerals

set_option autoImplicit false
set_option warningAsError true
namespace OrdinalProperties.Goodstein.Model
open Aperture Bridge Code
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open scoped Aperture.PRA.Packed
open L2Logic.CodedOmega.Literal
open L2Logic.CodedOmega.Literal.L2Transfer.ArithLaws
open Aperture.PRA.Packed.Parametric
variable {M:Type} [Ops M] [Aperture.PRA.Model M]

def powerM (e b:M):=at2 powerProgram e b
def digitM (b n e:M):=at3 digitProgram b n e
def sumM (k bc n tab:M):=at2 sumProgram k (pairN bc (pairN n tab))
def changeM (n bc:M):=at2 changeProgram n bc
def towerM (n b:M):=at2 towerProgram n b
def runM (n i:M):=at2 runLiteral i n

theorem powerZero (b:M):powerM Z b=O:=by
  unfold powerM at2 powerProgram;rw [Equations.recZ,constE];rfl
theorem powerSucc (e b:M):powerM (S e) b=timesM (powerM e b) b:=by
  unfold powerM powerProgram timesM at2
  rw [Equations.recS,twoE,Equations.proj,Equations.proj];rfl
theorem digitEq (b n e:M):digitM b n e=remM (quotM n (powerM e b)) b:=by
  unfold digitM digitProgram at3
  rw [twoE,twoE,twoE]
  simp only [Equations.proj]
  rfl

theorem weightedDigitModel (acc e b c n tab:M):
    at3 weightedDigit acc e (pairN (pairN b c) (pairN n tab)) =
      timesM (digitM b n e) (powerM (slot (P n ⊖ₚ e) tab) c) := by
  unfold at3 weightedDigit
  rw [twoE,threeEActual,twoE,lookupPrevM]
  simp only [oneE,Equations.proj]
  change timesM (digitM (F (F (pairN (pairN b c) (pairN n tab))))
    (F (G (pairN (pairN b c) (pairN n tab)))) e)
    (powerM (slot (P (F (G (pairN (pairN b c) (pairN n tab))))⊖ₚe)
      (G (G (pairN (pairN b c) (pairN n tab)))))
      (G (F (pairN (pairN b c) (pairN n tab))))) =_
  simp only [fstPair,sndPair]

theorem sumZero (bc n tab:M) : sumM Z bc n tab=Z:=by
  unfold sumM at2 sumProgram;rw [Equations.recZ,Equations.zero]
theorem sumSucc (e b c n tab:M) :
    sumM (S e) (pairN b c) n tab =
      sumM e (pairN b c) n tab ⊕ₚ timesM (digitM b n e)
        (powerM (slot (P n⊖ₚe) tab) c) := by
  unfold sumM at2 sumProgram
  rw [Equations.recS,addE,Equations.proj]
  change _ ⊕ₚ at3 weightedDigit _ e (pairN (pairN b c) (pairN n tab))=_
  rw [weightedDigitModel]
  rfl

theorem changeEq (n bc:M):changeM n bc=sumM n bc n (tableM changeStep bc n) := by
  unfold changeM changeProgram
  change courseM changeStep bc n=_
  rw [courseEq]
  unfold at3 changeStep sumM
  rw [twoE,Equations.proj,pairE,pairE,Equations.proj,Equations.proj,Equations.proj]
  rfl

theorem changeSumTerm (b c n e:M) (h:e<ₚn) :
    sumM (S e) (pairN b c) n (tableM changeStep (pairN b c) n)=
      sumM e (pairN b c) n (tableM changeStep (pairN b c) n)⊕ₚ
       timesM (digitM b n e) (powerM (changeM e (pairN b c)) c) := by
  rw [sumSucc,previousCorrect changeStep _ _ _ h]
  rfl

theorem towerZero (b:M): towerM Z b=O:=by
  unfold towerM at2 towerProgram;rw [Equations.recZ,constE];rfl
theorem towerSucc (n b:M): towerM (S n) b=powerM (towerM n b) b:=by
  unfold towerM towerProgram powerM at2
  rw [Equations.recS,twoE,Equations.proj,Equations.proj];rfl

theorem runZero (n:M):runM n Z=towerM (S n) (S (S n)):=by
  unfold runM at2 runLiteral initialLiteral towerM
  rw [Equations.recZ,twoE,incE,incE,incE,Equations.proj];rfl

theorem runSucc (n i:M):
    runM n (S i)=P (changeM (runM n i)
        (pairN (S (S n) ⊕ₚ i) (S (S (S n) ⊕ₚ i)))):=by
  unfold runM at2 runLiteral moveLiteral
  rw [Equations.recS,oneE,predE,twoE,pairE,incE,addE]
  simp only [incE,Equations.proj]
  rfl

#print axioms changeSumTerm
#print axioms runSucc
end OrdinalProperties.Goodstein.Model
