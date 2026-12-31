import OrdinalAnalysisAdaptersOrbitPositionsTyped436.IterativeTermBuilders
import NativeSelectedSemantics
set_option autoImplicit false
namespace NativeLongAsk.ParametricPR.Typed
open OrderPotential OrderFormation OrderGradedTyping
open IterativeCollapseTypes IterativeCollapseTerms
open NativeQuery.NativeSelectedSemantics (rawSucc rawPair pairFstTerm pairSndTerm)
open NativeQuery.NativeChurchBuilders (PairType)
variable {g : Nat} {Δ : List Kind} {Γ : List Ty} {A : Ty}

theorem castTerm {a b : Ty} (t : Tm g Δ Γ a) (h : a=b) :
    (t.cast h).term=t.term := by cases h; rfl

def cnBody (g : Nat) (Δ : List Kind) (Γ : List Ty) : Nat →
    Tm g (.star::Δ) (.var 0 :: .arr (.var 0) (.var 0) :: Γ) (.var 0)
  | 0 => Tm.var 0 rfl (varZeroG _ _)
  | n+1 => Tm.app (Tm.var 1 rfl (.arr (varZeroG _ _) (varZeroG _ _))) (cnBody g Δ Γ n)

def cn (n : Nat) : Tm g Δ Γ CN :=
  Tm.gen (Tm.lam (.arr (varZeroG _ _) (varZeroG _ _))
    (Tm.lam (varZeroG _ _) (cnBody g Δ (Γ.map (fun x=>x.ren (·+1))) n)))

def cnIter (n : Tm g Δ Γ CN) (hA : Graded g Δ A .star)
    (f : Tm g Δ Γ (.arr A A)) (x : Tm g Δ Γ A) : Tm g Δ Γ A :=
  ((n.spec A hA).app f).app x

def cnSucc (n : Tm g Δ Γ CN) : Tm g Δ Γ CN :=
  Tm.gen (Tm.lam (.arr (varZeroG _ _) (varZeroG _ _)) (Tm.lam (varZeroG _ _)
    (Tm.app (Tm.var 1 rfl (.arr (varZeroG _ _) (varZeroG _ _)))
      (cnIter (((n.weakType .star).weak (.arr (.var 0) (.var 0))).weak (.var 0))
        (varZeroG _ _) (Tm.var 1 rfl (.arr (varZeroG _ _) (varZeroG _ _))) (Tm.var 0 rfl (varZeroG _ _))))))

def numPairTy : Ty := record [CN,CN]
theorem numPairTyEq : numPairTy=PairType CN CN := rfl

theorem numPairFields (g : Nat) (Δ : List Kind) :
    ∀ a ∈ [CN,CN], Graded g Δ a .star := by
  intro a h
  simp at h
  subst a
  exact cnGraded _ _

theorem numPairG (g : Nat) (Δ : List Kind) : Graded g Δ numPairTy .star :=
  recordG (numPairFields g Δ)

def numPair (x y : Tm g Δ Γ CN) : Tm g Δ Γ numPairTy :=
  mkRecord (.cons x (.cons y .nil)) (numPairFields _ _)
def numFst (p : Tm g Δ Γ numPairTy) : Tm g Δ Γ CN :=
  project p (.first CN [CN]) (numPairFields _ _)
def numSnd (p : Tm g Δ Γ numPairTy) : Tm g Δ Γ CN :=
  project p (.next (.first CN [])) (numPairFields _ _)

theorem cnBodyTerm (g : Nat) (Δ : List Kind) (Γ : List Ty) (n : Nat) :
    (cnBody g Δ Γ n).term=NativeLongAsk.iterateBody n := by
  induction n with
  | zero=>rfl
  | succ n ih=>simp [cnBody,NativeLongAsk.iterateBody,Tm.app,Tm.var,ih]

theorem cnTerm (n : Nat) : (cn (g:=g) (Δ:=Δ) (Γ:=Γ) n).term=NativeLongAsk.numeral n := by
  simp [cn,NativeLongAsk.numeral,Tm.gen,Tm.lam,cnBodyTerm]

theorem cnIterTerm (n : Tm g Δ Γ CN) (hA : Graded g Δ A .star)
    (f : Tm g Δ Γ (.arr A A)) (x : Tm g Δ Γ A) :
    (cnIter n hA f x).term=.app (.app (.spec n.term A) f.term) x.term := rfl

theorem cnSuccTerm (n : Tm g Δ Γ CN) : (cnSucc n).term=rawSucc n.term := rfl

theorem numPairTerm (x y : Tm g Δ Γ CN) :
    (numPair x y).term=rawPair CN CN x.term y.term := rfl

theorem numFstTerm (p : Tm g Δ Γ numPairTy) :
    (numFst p).term=pairFstTerm CN CN p.term := by
  unfold numFst project
  simp only [Tm.app,castTerm,Tm.spec]
  rfl

theorem numSndTerm (p : Tm g Δ Γ numPairTy) :
    (numSnd p).term=pairSndTerm CN CN p.term := by
  unfold numSnd project
  simp only [Tm.app,castTerm,Tm.spec]
  rfl

#print axioms cnTerm
#print axioms cnSuccTerm
#print axioms numPairTerm
#print axioms numFstTerm
#print axioms numSndTerm
end NativeLongAsk.ParametricPR.Typed
