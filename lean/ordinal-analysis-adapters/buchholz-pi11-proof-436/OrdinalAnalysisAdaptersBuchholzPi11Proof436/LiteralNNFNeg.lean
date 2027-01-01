import OrdinalAnalysisAdaptersBuchholzPi11Proof436.LiteralNNFSubst
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open L2Logic.Arithmetized L2Logic.L2 L2Logic.ACA0.Context LogicCommon.Hilbert
open Aperture.Bridge

namespace FormEquiv
theorem doubleNeg {T : L2Form→Prop} (P : L2Form) : FormEquiv T (.neg (.neg P)) P :=
  ⟨(under T []).dne _,(under T []).dni _⟩
end FormEquiv

theorem nnfNeg {T : L2Form→Prop} (p : PR 2) (op : PR 3) (f : Formula) (n : Nat) (ts : Fin n→PATerm) :
    FormEquiv T ((nnfRelation p op f.neg n).compile ts) (.neg ((nnfRelation p op f n).compile ts)) := by
  induction f generalizing n with
  | arith s args b=>
    cases b
    · exact (FormEquiv.doubleNeg _).symm
    · exact FormEquiv.refl _
  | row i v b=>
    cases b
    · exact (FormEquiv.doubleNeg _).symm
    · exact FormEquiv.refl _
  | conj f g ih jh=>
    have h := (ih n ts).neg.imp (jh n ts)
    exact h.trans (((FormEquiv.doubleNeg _).imp (FormEquiv.refl _)).trans (FormEquiv.doubleNeg _).symm)
  | disj f g ih jh=>
    have h := (ih n ts).and (jh n ts)
    exact h.trans (((FormEquiv.refl _).imp (FormEquiv.doubleNeg _)).neg)
  | all f ih=>
    exact (FormEquiv.allRel (.neg (nnfRelation p op f.neg (n+1))) (nnfRelation p op f (n+1)) ts ts
      (fun t=>((ih _ _).neg.trans (FormEquiv.doubleNeg _)))).neg
  | ex f ih=>
    exact (FormEquiv.allRel (nnfRelation p op f.neg (n+1)) (.neg (nnfRelation p op f (n+1))) ts ts
      (fun t=>ih _ _)).trans (FormEquiv.doubleNeg _).symm

theorem ntermRenameSub (r : Nat→Nat) (v : NTerm) : v.rename r=v.subst (NTerm.var ∘ r) := by
  cases v <;> rfl

theorem renLiftSubLift (r : Nat→Nat) : subLift (NTerm.var ∘ r)=NTerm.var ∘ renLift r := by
  funext i
  cases i <;> rfl

theorem formulaRenameSub (r : Nat→Nat) (f : Formula) : f.rename r=f.subst (NTerm.var ∘ r) := by
  induction f generalizing r with
  | arith s args b=>simp only [Formula.rename,Formula.subst]; rfl
  | row i v b=>simp [Formula.rename,Formula.subst,ntermRenameSub]
  | conj f g ih jh=>simp [Formula.rename,Formula.subst,ih,jh]
  | disj f g ih jh=>simp [Formula.rename,Formula.subst,ih,jh]
  | all f ih=>simp [Formula.rename,Formula.subst,renLiftSubLift,ih]
  | ex f ih=>simp [Formula.rename,Formula.subst,renLiftSubLift,ih]

theorem nnfRename {T : L2Form→Prop} (p : PR 2) (op : PR 3) (f : Formula)
    {m n : Nat} (ts : Fin m→PATerm) (us : Fin n→PATerm) (ρ : Nat→Nat)
    (h : ∀ i,termAt ts i=termAt us (ρ i)) :
    FormEquiv T ((nnfRelation p op f m).compile ts) ((nnfRelation p op (f.rename ρ) n).compile us) := by
  rw [formulaRenameSub]
  exact nnfSubst p op f ts us (NTerm.var ∘ ρ) h

theorem nnfShift {T : L2Form→Prop} (p : PR 2) (op : PR 3) (f : Formula)
    {m : Nat} (ts : Fin m→PATerm) (v : PATerm) :
    FormEquiv T ((nnfRelation p op f m).compile ts)
      ((nnfRelation p op (f.rename Nat.succ) (m+1)).compile (Fin.cases v ts)) :=
  nnfRename p op f ts _ Nat.succ (fun i=>(termAtConsSucc ts v i).symm)

theorem nnfAt {T : L2Form→Prop} (p : PR 2) (op : PR 3) (f : Formula)
    {m : Nat} (ts : Fin m→PATerm) (v : NTerm) :
    FormEquiv T ((nnfRelation p op f (m+1)).compile (Fin.cases (ntermAt ts v) ts))
      ((nnfRelation p op (f.at v) m).compile ts) :=
  nnfSubst p op f _ ts (argSub v) (fun i=>by cases i with
    | zero=>rfl
    | succ i=>exact termAtConsSucc ts _ i)

#print axioms nnfNeg
#print axioms nnfAt
#print axioms nnfShift
end ParameterFreeReaders.Buchholz.ID.Candidates
