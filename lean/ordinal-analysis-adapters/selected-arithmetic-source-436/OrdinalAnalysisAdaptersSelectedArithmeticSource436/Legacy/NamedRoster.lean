import OrdinalAnalysisAdaptersSelectedArithmeticSource436.Legacy.NamedAt
import OrdinalAnalysisAdaptersSelectedArithmeticSource436.Legacy.ScopedRep
import ArithmeticCalculusL2.LexicalSyntax

set_option autoImplicit false
namespace ArithmeticCalculusL2.Named
open ArithmeticCalculusL2.Scoped L2Logic.L2 L2Logic.ACA0.Context
open PALogic.Spec.PA (Term)
variable {n r : Nat}

def numUpVec {n : Nat} (lo : Nat) : (m : Nat)→(Nat→N n)→(Nat→N (n+m))
  | 0,ρ=>ρ
  | m+1,ρ=>numUp (numUpVec (lo+1) m ρ) lo

theorem numberUpVecOld (lo m : Nat) (ρ : Nat→N n) (t : Term)
    (h : ∀ x∈t.vars,x<lo) :
    number (numUpVec lo m ρ) t=legacyShift m (number ρ t) := by
  induction m generalizing lo with
  | zero=>rfl
  | succ m ih=>
    rw [numUpVec,numberUpFresh,legacyShift,ih (lo+1) (by intro x hx;have :=h x hx;omega)]
    intro he
    have :=h lo he
    omega

theorem numUpVecNew (lo m : Nat) (ρ : Nat→N n) (i : Fin m) :
    numUpVec lo m ρ (lo+i.val)=N.atN (⟨i.val,by omega⟩ : Fin (n+m)) := by
  induction m generalizing lo with
  | zero=>exact Fin.elim0 i
  | succ m ih=>
    cases i using Fin.cases with
    | zero=>simp [numUpVec,numUp,putName]
    | succ i=>
      rw [numUpVec,numUp,putName]
      simp only [Fin.val_succ]
      rw [ite_eq_right (by omega : lo+(i.val+1)≠lo)]
      have e : lo+(i.val+1)=lo+1+i.val := by omega
      rw [e,ih (lo+1) i]
      rfl

def scopedExNegative {n r : Nat} : (m : Nat)→F (n+m) r→F n r
  | 0,a=>a
  | m+1,a=>scopedExNegative m (.neg (.allN (.neg a)))

theorem scopedExNormalize (m : Nat) (a : F (n+m) r) :
    (legacyScopedEx m a).normalize=scopedExNegative m a.normalize := by
  induction m with
  | zero=>rfl
  | succ m ih=>rw [legacyScopedEx,ih,scopedExNegative,F.normalize]

theorem namedExVector (lo m : Nat) (p : Form) (ρ : Nat→N n) (σ : Nat→Fin r) :
    formula ρ σ (legacyExVec lo m p)=
      scopedExNegative m (formula (numUpVec lo m ρ) σ p) := by
  induction m generalizing lo p with
  | zero=>rfl
  | succ m ih=>
    rw [legacyExVec,ih (lo+1),scopedExNegative,numUpVec]
    rfl

def scopedConjNegative {n r : Nat} : (m : Nat)→(Fin m→F n r)→F n r
  | 0,_=>.neg (.neg (.eq .zero .zero))
  | m+1,f=>.neg (.imp (f 0) (.neg (scopedConjNegative m (fun i=>f i.succ))))

theorem scopedConjNormalize (m : Nat) (f : Fin m→F n r) :
    (legacyScopedConj m f).normalize=scopedConjNegative m (fun i=>(f i).normalize) := by
  induction m with
  | zero=>rfl
  | succ m ih=>rw [legacyScopedConj,F.normalize,scopedConjNegative,ih]

theorem namedConjunction (m : Nat) (f : Fin m→Form) (ρ : Nat→N n) (σ : Nat→Fin r) :
    formula ρ σ (legacyConjunction m f)=
      scopedConjNegative m (fun i=>formula ρ σ (f i)) := by
  induction m with
  | zero=>rfl
  | succ m ih=>simp only [legacyConjunction,Form.and,formula,scopedConjNegative,ih]

theorem squarePairNamed (ρ : Nat→N n) (a b : Term) :
    number ρ (squarePair a b)=legacyScopedPair (number ρ a) (number ρ b) := rfl

#print axioms numberUpVecOld
#print axioms numUpVecNew
#print axioms namedExVector
#print axioms namedConjunction
end ArithmeticCalculusL2.Named

