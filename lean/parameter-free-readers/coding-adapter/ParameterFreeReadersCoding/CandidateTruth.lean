import ParameterFreeReadersCoding.CandidateSourceStep
import ParameterFreeReadersCoding.PRGraphEquations
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open ParameterFreeReaders.Numeric Aperture.Bridge Aperture.KB
open PRSource (combinedTruth combinedGraphParity combinedZero combinedOdd GraphParity)

/-- Disjoint odd direct-predicate codes, avoiding the even positive
literal PR-function graph namespace. Zero is the exact history order. -/
def codedRuntimeSymbols (row : Nat) : RuntimeSymbols :=
  ⟨row,1,3,5,7,9,11,13⟩
def stepSymbol : Nat := 15
def ltSymbol : Nat := 17
def eqSymbol : Nat := 19

def runtimeExtra (history : PR 2) (p : PR 3) (s : Nat) (xs : List Nat) : Bool :=
  match s,xs with
  | 0,[x,y]=>decide (test history x y=1)
  | 1,[v]=>decide (v=pack [0,((unpack v)[1]?).getD 0])
  | 3,[v]=>decide (v=pack [1,((unpack v)[1]?).getD 0,((unpack v)[2]?).getD 0])
  | 5,[v]=>decide (v=pack [2,((unpack v)[1]?).getD 0,((unpack v)[2]?).getD 0])
  | 7,[v,k,c]=>decide (c=pack [1,v,k])
  | 9,[v,a,k,c]=>decide (c=pack [2,v,a,k])
  | 11,[t,e,k,c]=>decide (c=pack [0,t,e,k])
  | 13,[v,k,c]=>decide (c=pack [0,((unpack v)[1]?).getD 0,((unpack v)[2]?).getD 0,k])
  | 15,[c,x,d]=>decide (test (runtimePR p) x d=c+1)
  | 17,[x,y]=>decide (x<y)
  | 19,[x,y]=>decide (x=y)
  | 21,[k,c]=>
    let v := ((unpack c)[1]?).getD 0
    decide (c=pack [1,v,k] ∧ v=pack [0,((unpack v)[1]?).getD 0])
  | 23,[i,n,z,f,k,c]=>decide (c=pack [3,i,n,z,f,k])
  | _,_=>false

def runtimeTruth (history : PR 2) (p : PR 3) := combinedTruth (runtimeExtra history p)

theorem runtimeParity (history : PR 2) (p : PR 3) : GraphParity (runtimeTruth history p) :=
  combinedGraphParity _

theorem truthHistory (history : PR 2) (p : PR 3) (x y : Nat) :
    runtimeTruth history p 0 [x,y]=true ↔ test history x y=1 := by
  rw [runtimeTruth,combinedZero]
  simp [runtimeExtra]

theorem runtimeTruthOdd (history : PR 2) (p : PR 3) (s : Nat) (xs : List Nat) :
    runtimeTruth history p (2*s+1) xs=runtimeExtra history p (2*s+1) xs := combinedOdd _ _ _

theorem truthRet (history : PR 2) (p : PR 3) (v k c : Nat) :
    runtimeTruth history p 7 [v,k,c]=true ↔ c=pack [1,v,k] := by
  rw [show 7=2*3+1 by decide,runtimeTruthOdd]
  simp [runtimeExtra]

theorem truthCall (history : PR 2) (p : PR 3) (v a k c : Nat) :
    runtimeTruth history p 9 [v,a,k,c]=true ↔ c=pack [2,v,a,k] := by
  rw [show 9=2*4+1 by decide,runtimeTruthOdd]
  simp [runtimeExtra]

theorem truthEval (history : PR 2) (p : PR 3) (t e k c : Nat) :
    runtimeTruth history p 11 [t,e,k,c]=true ↔ c=pack [0,t,e,k] := by
  rw [show 11=2*5+1 by decide,runtimeTruthOdd]
  simp [runtimeExtra]

theorem truthStep (history : PR 2) (p : PR 3) (c x d : Nat) :
    runtimeTruth history p stepSymbol [c,x,d]=true ↔ test (runtimePR p) x d=c+1 := by
  rw [stepSymbol,show 15=2*7+1 by decide,runtimeTruthOdd]
  simp [runtimeExtra]

theorem truthLt (history : PR 2) (p : PR 3) (x y : Nat) :
    runtimeTruth history p ltSymbol [x,y]=true ↔ x<y := by
  rw [ltSymbol,show 17=2*8+1 by decide,runtimeTruthOdd]
  simp [runtimeExtra]

theorem truthEq (history : PR 2) (p : PR 3) (x y : Nat) :
    runtimeTruth history p eqSymbol [x,y]=true ↔ x=y := by
  rw [eqSymbol,show 19=2*9+1 by decide,runtimeTruthOdd]
  simp [runtimeExtra]

theorem truthNumeral (history : PR 2) (p : PR 3) (v : Nat) :
    runtimeTruth history p 1 [v]=true ↔ v=pack [0,((unpack v)[1]?).getD 0] := by
  rw [show 1=2*0+1 by decide,runtimeTruthOdd]
  simp [runtimeExtra]

theorem truthNumReturn (history : PR 2) (p : PR 3) (k c : Nat) :
    runtimeTruth history p 21 [k,c]=true ↔
    c=pack [1,((unpack c)[1]?).getD 0,k] ∧
      ((unpack c)[1]?).getD 0=pack [0,((unpack (((unpack c)[1]?).getD 0))[1]?).getD 0] := by
  rw [show 21=2*10+1 by decide,runtimeTruthOdd]
  simp [runtimeExtra]

theorem truthLoop (history : PR 2) (p : PR 3) (i n z f k c : Nat) :
    runtimeTruth history p 23 [i,n,z,f,k,c]=true ↔ c=pack [3,i,n,z,f,k] := by
  rw [show 23=2*11+1 by decide,runtimeTruthOdd]
  simp [runtimeExtra]

#print axioms runtimeParity
#print axioms truthStep
end ParameterFreeReaders.Buchholz.ID.Candidates
