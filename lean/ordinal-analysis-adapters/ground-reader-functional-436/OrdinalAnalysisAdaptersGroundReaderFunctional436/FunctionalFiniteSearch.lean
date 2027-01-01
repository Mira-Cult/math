import OrdinalAnalysisAdaptersGroundReaderFunctional436.FunctionalArithmeticLeaves
/-! Literal bounded search in the elementary functional language.
The accumulator is zero until the first failed Boolean test, then
retains the positive index. No unbounded minimization is used. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace Ground.Elementary.Functional
open Aperture.Bridge Aperture.Code Aperture.Batch

def scanStepPR : PR 3 :=
  chooseZero (.proj 0) (chooseZero (.proj 2) .zero (inc (.proj 1))) (.proj 0)

def scanStep {Γ : List Ty} (g : Term Γ FTy) : Term Γ (.arr .nat (.arr .nat .nat)) :=
  .lam (.lam (.prim scanStepPR (Fin.cases (.var (.there .here))
    (Fin.cases (.var .here) (fun _=>.app (g.rename (fun {_} i=>.there (.there i))) (.var .here))))))

def scan {Γ : List Ty} (n : Term Γ .nat) (g : Term Γ FTy) : Term Γ .nat :=
  .recN n .zero (scanStep g)

def scanVal (g : Nat→Nat) : Nat→Nat
  | 0=>0
  | n+1=>if scanVal g n=0 then if g n=0 then 0 else n+1 else scanVal g n

theorem scanStepExact {Γ : List Ty} (g : Term Γ FTy) (f : Nat→Nat) (ρ : DEnv Γ)
    (v i : Nat) : (scanStep g).den f ρ v i =
      if v=0 then (if g.den f ρ i=0 then 0 else i+1) else v := by
  let args : Fin 3→Term (.nat::.nat::Γ) .nat :=
    Fin.cases (.var (.there .here)) (Fin.cases (.var .here)
      (fun _=>.app (g.rename (fun {_} j=>.there (.there j))) (.var .here)))
  change scanStepPR.eval (fun k=>(args k).den f (extendD (extendD ρ v) i))=_
  have eq : (g.rename (fun {_} j=>(Var.there (Var.there j) : Var (.nat::.nat::Γ) _))).den f (extendD (A:=.nat) (extendD (A:=.nat) ρ v) i)=g.den f ρ :=
    Term.rename_den (fun {_} j=>(Var.there (Var.there j) : Var (.nat::.nat::Γ) _)) g f ρ
      (extendD (A:=.nat) (extendD (A:=.nat) ρ v) i) (fun {_} _=>rfl)
  have a : (fun k=>(args k).den f (extendD (extendD ρ v) i))=
      cons v (cons i (cons (g.den f ρ i) Fin.elim0)) := by
    funext k
    refine Fin.cases rfl (fun k=>Fin.cases rfl (fun k=>Fin.cases ?_ (fun z=>z.elim0) k) k) k
    change (g.rename (fun {_} j=>(Var.there (Var.there j) : Var (.nat::.nat::Γ) _))).den f (extendD (A:=.nat) (extendD (A:=.nat) ρ v) i) i=_
    rw [eq]
    rfl
  rw [a]
  unfold scanStepPR
  rw [runChoose,runChoose,runInc]
  rfl

theorem scanExact {Γ : List Ty} (n : Term Γ .nat) (g : Term Γ FTy) (f : Nat→Nat) (ρ : DEnv Γ) :
    (scan n g).den f ρ=scanVal (g.den f ρ) (n.den f ρ) := by
  unfold scan
  simp only [Term.den]
  have e : (fun i v=>(scanStep g).den f ρ v i)=
      (fun i v=>if v=0 then if g.den f ρ i=0 then 0 else i+1 else v) := by
    funext i v
    exact scanStepExact g f ρ v i
  rw [e]
  generalize n.den f ρ=k
  induction k with
  | zero=>rfl
  | succ k ih=>simp [scanVal,ih]

theorem scanZero (g : Nat→Nat) (n : Nat) :
    scanVal g n=0↔∀ i<n,g i=0 := by
  induction n with
  | zero=>simp [scanVal]
  | succ n ih=>
    by_cases h:scanVal g n=0
    · simp only [scanVal,h,ite_true]
      constructor
      · intro k i hi
        by_cases e:i=n
        · subst i
          split at k <;> simp_all
        · exact ih.mp h i (by omega)
      · intro all
        simp [all n (by omega)]
    · simp only [scanVal,h,ite_false]
      constructor
      · exact False.elim
      · intro all
        exact False.elim (h (ih.mpr (fun i hi=>all i (by omega))))

theorem scanNonzero (g : Nat→Nat) (n : Nat) (h : scanVal g n≠0) :
    (scanVal g n)-1<n ∧ g ((scanVal g n)-1)≠0 := by
  induction n with
  | zero=>exact False.elim (h rfl)
  | succ n ih=>
    by_cases a:scanVal g n=0
    · by_cases b:g n=0
      · exfalso
        exact h (by simp [scanVal,a,b])
      · simp [scanVal,a,b]
    · have k:=ih a
      simp only [scanVal,a,ite_false]
      exact ⟨by omega,k.2⟩

def allScan {Γ : List Ty} (n : Term Γ .nat) (g : Term Γ FTy) := scan n g

def failedIndex {Γ : List Ty} (n : Term Γ .nat) (g : Term Γ FTy) :=
  unary Aperture.Code.pred (scan n g)

theorem failedIndexExact {Γ : List Ty} (n : Term Γ .nat) (g : Term Γ FTy) (f : Nat→Nat) (ρ : DEnv Γ)
    (h : (allScan n g).den f ρ≠0) :
    (failedIndex n g).den f ρ<n.den f ρ ∧ g.den f ρ ((failedIndex n g).den f ρ)≠0 := by
  unfold allScan at h
  rw [scanExact] at h
  unfold failedIndex
  rw [unary_den,runPred,scanExact]
  exact scanNonzero _ _ h

#print axioms scan
#print axioms scanExact
#print axioms failedIndexExact
end Ground.Elementary.Functional
