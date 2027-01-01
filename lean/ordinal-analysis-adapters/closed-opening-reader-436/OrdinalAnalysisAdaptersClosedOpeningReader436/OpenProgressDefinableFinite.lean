import OrdinalAnalysisAdaptersClosedOpeningReader436.OpenProgressDefinable
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.UniformHenkin.Seed
variable {V : Type} {B : Bank} {truth : V→Nat→List Nat→Bool}
variable (s : Seed B truth) (eq : Nat)
variable (hEq : ∀ v x y,truth v eq [x,y]=true ↔ x=y)
noncomputable section

def prefixVec {X : Type} : {k n : Nat} → (Fin k→X)→(Fin n→X)→Fin (n+k)→X
  | 0, _,_,xs => xs
  | k+1,n,ys,xs => Fin.cases (ys 0) (prefixVec (k:=k) (n:=n) (ys ∘ Fin.succ) xs)

theorem prefixVecLeft {X : Type} {k n : Nat} (ys : Fin k→X) (xs : Fin n→X)
    (i : Fin k) : prefixVec ys xs ⟨i.val,by omega⟩=ys i := by
  induction k with
  | zero=>exact Fin.elim0 i
  | succ k ih=>
    refine Fin.cases ?_ (fun j=>?_) i
    · rfl
    · exact ih (ys ∘ Fin.succ) j

theorem prefixVecRight {X : Type} {k n : Nat} (ys : Fin k→X) (xs : Fin n→X)
    (i : Fin n) : prefixVec ys xs ⟨k+i.val,by omega⟩=xs i := by
  induction k with
  | zero=>simp [prefixVec]
  | succ k ih=>
    have hi := i.isLt
    have h : k+1+i.val=(k+i.val)+1 := by omega
    rw [show (⟨k+1+i.val,by omega⟩ : Fin (n+(k+1)))=
      Fin.succ (⟨k+i.val,by omega⟩ : Fin (n+k)) from Fin.ext h]
    exact ih (ys ∘ Fin.succ)

namespace Definable
variable {s eq hEq}
def top (n : Nat) : s.Definable eq hEq (fun _ : Fin n→s.Carrier eq hEq=>True) :=
  ⟨.arith eq [.num 0,.num 0] true,fun _=>s.zero eq hEq,fun xs=>by
    constructor
    · intro _;trivial
    · intro _
      exact s.evalProof eq hEq _ (UniformInitial.ofParametric s.valuation
        (ParametricProof.arithmetic eq [.num 0,.num 0] true (fun v _=>(hEq v 0 0).mpr rfl))) _⟩

def bottom (n : Nat) : s.Definable eq hEq (fun _ : Fin n→s.Carrier eq hEq=>False) :=
  (top (s:=s) (eq:=eq) (hEq:=hEq) n).neg.congr (fun _=>by simp)

def finiteConj {n : Nat} : (k : Nat) →
    (P : Fin k→(Fin n→s.Carrier eq hEq)→Prop) →
    (d : ∀ i,s.Definable eq hEq (P i)) →
    s.Definable eq hEq (fun xs=>∀ i,P i xs)
  | 0,P,_=> (top (s:=s) (eq:=eq) (hEq:=hEq) n).congr (fun _=>by simp)
  | k+1,P,d=> ((d 0).conj (finiteConj k (P ∘ Fin.succ) (fun i=>d i.succ))).congr
      (fun xs=>by
        constructor
        · rintro ⟨a,b⟩ i
          exact Fin.cases a b i
        · intro h;exact ⟨h 0,fun i=>h i.succ⟩)

def hideFirst {n : Nat} : (k : Nat) →
    {P : (Fin (n+k)→s.Carrier eq hEq)→Prop} →
    s.Definable eq hEq P →
    s.Definable eq hEq (fun xs=>∃ ys : Fin k→s.Carrier eq hEq,P (prefixVec ys xs))
  | 0,_,d => d.congr (fun xs=>by
    constructor
    · intro h;exact ⟨Fin.elim0,h⟩
    · rintro ⟨ys,h⟩;exact h)
  | k+1,P,d =>
    (hideFirst k d.ex).congr (fun xs=>by
      constructor
      · rintro ⟨ys,y,hy⟩
        refine ⟨Fin.cases y ys,?_⟩
        have e : prefixVec (Fin.cases y ys) xs=Fin.cases y (prefixVec ys xs) := rfl
        simpa only [e] using hy
      · rintro ⟨ys,hy⟩
        refine ⟨ys ∘ Fin.succ,ys 0,?_⟩
        exact hy)

end Definable

#print axioms Definable.finiteConj
#print axioms Definable.hideFirst
end
end ParameterFreeReaders.Buchholz.ID.UniformHenkin.Seed
