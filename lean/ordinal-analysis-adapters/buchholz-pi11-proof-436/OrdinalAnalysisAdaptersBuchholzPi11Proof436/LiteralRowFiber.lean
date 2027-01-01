import OrdinalAnalysisAdaptersBuchholzPi11Proof436.LiteralRowOperator
import L2Logic.RelationComprehension
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open Aperture.Bridge
open L2Logic.Arithmetized L2Logic.L2 L2Logic.ACA0.Context LogicCommon.Hilbert
open L2Logic.Pi11CA0.Accessibility

namespace FormEquiv
theorem iff {T : L2Form→Prop} {P Q R S : L2Form} (h : FormEquiv T P Q) (g : FormEquiv T R S) :
    FormEquiv T (.iff P R) (.iff Q S) := (h.imp g).and (g.imp h)
end FormEquiv

def fiberBody {n : Nat} (R : Relation (n+1)) (S : Nat) : Relation (n+1) :=
  .iff (.mem S (.proj 0)) R

theorem fiberSpecEquiv {T : L2Form→Prop} {n : Nat} (R : Relation (n+1))
    (ts : Fin n→PATerm) (S x : Nat) (hx : ∀ i,x∉(ts i).vars) :
    FormEquiv T (Relation.relationFiberSpec R ts S x) ((Relation.all (fiberBody R S)).compile ts) := by
  let xs : Fin (n+1)→PATerm:=Fin.cases (.var x) ts
  have e : FormEquiv T (.iff (.mem (.var x) S) (R.compile xs))
      ((fiberBody R S).compile xs) :=
    (projMemEquiv xs S 0).symm.iff (FormEquiv.refl _)
  exact (e.all0 x).trans (FormEquiv.ofDerives (fun _=>Relation.compileAllRename (fiberBody R S) ts x hx))

theorem fiberAt {T : L2Form→Prop} {Γ : List L2Form} {n : Nat} (R : Relation (n+1))
    (ts : Fin n→PATerm) (S x : Nat) (hx : ∀ i,x∉(ts i).vars)
    (h : Deriv T Γ (Relation.relationFiberSpec R ts S x)) (v : PATerm) :
    CtxEquiv T Γ (.mem v S) (R.compile (Fin.cases v ts)) := by
  have all := (fiberSpecEquiv R ts S x hx).mp h
  have hv := Relation.allCompileElim (fiberBody R S) ts v all
  have hIff : Deriv T Γ (.iff (((Relation.mem S (.proj 0)) : Relation (n+1)).compile (Fin.cases v ts))
      (R.compile (Fin.cases v ts))) := hv
  have hh : CtxEquiv T Γ (((Relation.mem S (.proj 0)) : Relation (n+1)).compile (Fin.cases v ts))
      (R.compile (Fin.cases v ts)) :=
    ⟨(under T Γ).iff_mp hIff,(under T Γ).iff_mpr hIff⟩
  exact (CtxEquiv.ofForm (projMemEquiv (Fin.cases v ts) S 0).symm).trans hh

theorem arithSafeSet (P : L2Form) (h : IsArith P) (X Y : Nat) : SafeSubst1 X Y P := by
  induction P <;> simp_all [IsArith,SafeSubst1]

theorem arithSubstFreshSet (P : L2Form) (h : IsArith P) (X Y : Nat)
    (fresh : X∉P.freeSetVars) : P.subst1 X Y=P := by
  induction P <;> simp_all [IsArith,Form.subst1,Form.freeSetVars]
  intro hEq
  exact False.elim (fresh hEq.symm)

theorem rowLeastSet {T : L2Form→Prop} {Γ : List L2Form} (p : PR 2) (op : PR 3)
    (i : Nat) (R : Formula) (hR : R.lower i) (S : Nat)
    (hRow : Deriv T Γ (rowSpec (runtimeRowData p op i R hR)))
    (hProg : Deriv T Γ (prog (runtimeRowData p op i R hR) S)) :
    Deriv T Γ (.all0 1 (.imp (.mem (.var 1) i) (.mem (.var 1) S))) := by
  let d:=runtimeRowData p op i R hR
  have l : Deriv T Γ (least d):=mp ((under T Γ).and_right _ _) hRow
  have hAr : IsArith (.imp (prog d d.X) (.all0 d.x (.imp (mem d.x d.W) (mem d.x d.X)))) := by
    unfold prog pred my mem
    simp only [IsArith]
    exact ⟨⟨d.arithM,⟨d.arithL,by exact ⟨True.intro,True.intro⟩⟩,trivial⟩,trivial,trivial⟩
  have inst:=all1Elim l S (arithSafeSet _ hAr d.X S)
  have hEdge:=arithSubstFreshSet d.L d.arithL d.X S d.freshX_L
  have e : (L2Logic.L2.Form.imp (prog d d.X) (.all0 d.x (.imp (mem d.x d.W) (mem d.x d.X)))).subst1 d.X S =
      .imp (prog d S) (.all0 1 (.imp (.mem (.var 1) i) (.mem (.var 1) S))) := by
    unfold prog pred my mem
    simp only [Form.subst1]
    rw [hEdge]
    have hne : d.W≠d.X:=d.distinct
    simp [hne]
    and_intros <;> rfl
  rw [e] at inst
  exact mp inst hProg

#print axioms fiberAt
#print axioms rowLeastSet
end ParameterFreeReaders.Buchholz.ID.Candidates
