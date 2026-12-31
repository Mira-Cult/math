import OrdinalAnalysisAdaptersGoodsteinMathlib436.NativeAlphabetListModel
import OrdinalAnalysisAdaptersGoodsteinMathlib436.NativeGoodsteinL2Transfer
import OrdinalAnalysisAdaptersGoodsteinMathlib436.NativeGoodsteinWOFresh

/-! Literal minimum-element formulation of the exact finite alphabet,
with its zero-level theorem in the original ACA0 calculus. -/
set_option autoImplicit false
set_option warningAsError true
namespace OrdinalProperties.Goodstein
open Aperture Bridge Code
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open scoped Aperture.PRA.Packed
open Aperture.PRA.Object
open BeeperPA.Ordinal.Coding BeeperPA.Ordinal.Coding.Model
open OrdinalProperties.Goodstein.Coded OrdinalProperties.Goodstein.Model

def domainZeroMatrix:Fm:=.imp (.eq (Tm.two domainCode .zero (.var 0)) (.succ .zero)) (.eq (.var 0) .zero)
theorem domainZeroDerives:Derives plain [] domainZeroMatrix:=by
  apply complete
  intro M _ _ _ ν _
  simp only [domainZeroMatrix,Fm.holds,Tm.valTwo,Tm.valZero,Tm.valSucc,Tm.val]
  exact domainZeroOnly _

def noSelfMatrix:Fm:=.imp (.eq (Tm.two rawLess (.var 0) (.var 0)) (.succ .zero)) .bot
theorem noSelfDerives:Derives plain [] noSelfMatrix:=by
  apply complete
  intro M _ _ _ ν _
  simp only [noSelfMatrix,Fm.holds,Tm.valTwo,Tm.valSucc,Tm.valZero,Tm.val]
  intro h
  have h':lessM (ν 0) (ν 0)=O:=h
  rw [lessIrreflexive] at h'
  exact Equations.nz _ h'.symm

end OrdinalProperties.Goodstein

namespace OrdinalProperties.Goodstein.Coded
open L2Logic.L2 L2Logic.CodedOmega L2Logic.ACA0.Context
open PALogic.Spec.PA PALogic.PRRepresentation
open Aperture.Bridge
open Aperture.PRA.Object (Tm Fm)
open BeeperPA.Ordinal.Coding
variable {T:L2Logic.L2.Form→Prop}{Γ:List L2Logic.L2.Form}

def alphabetMember (X:Nat)(j a:Term):L2Logic.L2.Form:=
  .and (.mem a X) (graph domainCode (v2 j a) (.num 1))
def alphabetNonempty (X:Nat)(j:Term):L2Logic.L2.Form:=
  .ex0 0 (alphabetMember X j (.var 0))
def alphabetLeast (X:Nat)(j:Term):L2Logic.L2.Form:=
  .ex0 0 (.and (alphabetMember X j (.var 0))
    (.all0 1 (.imp (alphabetMember X j (.var 1))
      (.neg (graph rawLess (v2 (.var 1) (.var 0)) (.num 1))))))
def alphabetMinimum (j:Term):L2Logic.L2.Form:=
  .all1 0 (.imp (alphabetNonempty 0 j) (alphabetLeast 0 j))

theorem domainZeroRead (a:Term)(h:D T Γ (graph domainCode (v2 .zero a) (.num 1))):
    D T Γ (.eq a .zero):=by
  let ρ:Nat→Term:=fun _=>a
  have atv:D T Γ (termGraph (.var 0) ρ a):=(termVar 0 ρ _ Γ).mpr (eqRefl _)
  have z:D T Γ (termGraph .zero ρ .zero):=termZeroGraph _
  have o:D T Γ (termGraph (.succ .zero) ρ (.num 1)):=termSuccGraph ρ .zero .zero z
  have d:D T [] (translate ρ domainZeroMatrix):=praLiteralTransfer (T:=T) domainZeroDerives ρ
  have h':D T Γ (translate ρ (.eq (Tm.two domainCode .zero (.var 0)) (.succ .zero))):=
    (twoEqRead domainCode _ _ _ ρ _ _ _ z atv o).mpr h
  exact eqElim (.var 0) .zero ρ _ _ (mp (weaken d (by simp)) h') atv z

theorem noSelfRead (a:Term):D T Γ (.neg (graph rawLess (v2 a a) (.num 1))):=by
  let ρ:Nat→Term:=fun _=>a
  let p:=graph rawLess (v2 a a) (.num 1)
  let Δ:=Γ++[p]
  have atv:D T Δ (termGraph (.var 0) ρ a):=(termVar 0 ρ _ Δ).mpr (eqRefl _)
  have o:D T Δ (termGraph (.succ .zero) ρ (.num 1)):=termSuccGraph ρ .zero .zero (termZeroGraph _)
  have d:D T [] (translate ρ noSelfMatrix):=praLiteralTransfer (T:=T) noSelfDerives ρ
  have q:D T Δ (translate ρ (.eq (Tm.two rawLess (.var 0) (.var 0)) (.succ .zero))):=
    (twoEqRead rawLess _ _ _ ρ _ _ _ atv atv o).mpr (hyp (by simp [Δ,p]))
  have bot:D T Δ L2Logic.L2.Form.bot:=mp (weaken d (by simp)) q
  have bad:D T Γ (.imp p L2Logic.L2.Form.bot):=introImp bot
  exact mp ((under T Γ).contrapos bad) ((under T Γ).mp ((under T Γ).dni _) (eqRefl .zero))

theorem alphabetMinimumZero : L2Logic.ACA0.Derives T (alphabetMinimum .zero):=by
  change D T [] (.all1 0 (.imp (alphabetNonempty 0 .zero) (alphabetLeast 0 .zero)))
  apply gen1
  · apply introImp
    let Δ:List L2Logic.L2.Form:=[alphabetNonempty 0 .zero]
    have ne:D T Δ (alphabetNonempty 0 .zero):=hyp (by simp [Δ])
    change D T Δ (.ex0 0 (alphabetMember 0 .zero (.var 0))) at ne
    apply ex0Elim ne
    · let Θ:=Δ++[alphabetMember 0 .zero (.var 0)]
      have p:D T Θ (alphabetMember 0 .zero (.var 0)):=hyp (by simp [Θ])
      have a:D T Θ (graph domainCode (v2 .zero (.var 0)) (.num 1)):=mp ((under T Θ).and_right _ _) p
      have eq:=domainZeroRead (.var 0) a
      let Ξ:=Θ++[alphabetMember 0 .zero (.var 1)]
      have b:D T Ξ (alphabetMember 0 .zero (.var 1)):=hyp (by simp [Ξ])
      have e1:=domainZeroRead (.var 1) (mp ((under T Ξ).and_right _ _) b)
      have ext:∀ q∈Θ,q∈Ξ:=fun q h=>List.mem_append_left _ h
      have e:D T Ξ (.eq (.var 1) (.var 0)):=eqTrans e1 (eqSymm (weaken eq ext))
      let Q:=graph rawLess (v2 (.var 1) (.var 0)) (.num 1)
      let Ψ:=Ξ++[Q]
      have ext1:∀ p∈Ξ,p∈Ψ:=fun p h=>List.mem_append_left _ h
      have d:D T Ψ Q:=hyp (by simp [Ψ])
      have er:∀ i,D T Ψ (.eq (v2 (.var 1) (.var 0) i) (v2 (.var 0) (.var 0) i)):=by
        intro i
        exact Fin.cases (weaken e ext1) (fun j=>Fin.cases (eqRefl _) (fun k=>Fin.elim0 k) j) i
      have bad:D T Ψ (graph rawLess (v2 (.var 0) (.var 0)) (.num 1)):=
        graphEqArgs rawLess _ _ _ er d
      have nb:D T Ψ (.neg (graph rawLess (v2 (.var 0) (.var 0)) (.num 1))):=noSelfRead (.var 0)
      have bot:D T Ψ L2Logic.L2.Form.bot:=mp (mp ((under T Ψ).ex_falso _ _) nb) bad
      have neg:D T Ξ (.neg Q):=mp ((under T Ξ).contrapos (introImp bot)) ((under T Ξ).mp ((under T Ξ).dni _) (eqRefl .zero))
      have low:D T Θ (.all0 1 (.imp (alphabetMember 0 .zero (.var 1)) (.neg Q))):=by
        apply gen0 (introImp neg)
        intro f hf
        simp [Θ,Δ] at hf
        rcases hf with rfl|rfl
        · change 1∉(L2Logic.L2.Form.ex0 0 (alphabetMember 0 .zero (.var 0))).freeNumVars
          -- Both the membership and graph input terms avoid variable 1.
          have f:1∉(alphabetMember 0 .zero (.var 0)).freeNumVars:=by
            unfold alphabetMember
            simp only [L2Logic.L2.Form.and,L2Logic.L2.Form.freeNumVars,List.mem_append,not_or]
            exact ⟨by decide,graphFreshNumber domainCode _ _ 1 (by intro i;exact Fin.cases (by decide) (fun k=>Fin.cases (by decide) (fun j=>Fin.elim0 j) k) i) (by decide)⟩
          simp only [L2Logic.L2.Form.ex0,L2Logic.L2.Form.freeNumVars,List.mem_filter];exact fun h=>f h.1
        · unfold alphabetMember
          simp only [L2Logic.L2.Form.and,L2Logic.L2.Form.freeNumVars,List.mem_append,not_or]
          exact ⟨by decide,graphFreshNumber domainCode _ _ 1 (by intro i;exact Fin.cases (by decide) (fun k=>Fin.cases (by decide) (fun j=>Fin.elim0 j) k) i) (by decide)⟩
      change D T Θ (.ex0 0 (.and (alphabetMember 0 .zero (.var 0))
        (.all0 1 (.imp (alphabetMember 0 .zero (.var 1)) (.neg Q)))))
      apply ex0Intro (s:=.var 0) (safeNumSelf _ _)
      rw [substNumSelf]
      exact (under T Θ).and_intro p low
    · intro f hf
      simp [Δ] at hf;subst f
      unfold alphabetNonempty L2Logic.L2.Form.ex0
      simp only [L2Logic.L2.Form.freeNumVars,List.mem_filter]
      simp
    · unfold alphabetLeast L2Logic.L2.Form.ex0
      simp only [L2Logic.L2.Form.freeNumVars,List.mem_filter]
      simp
  · simp

#print axioms domainZeroDerives
#print axioms noSelfDerives
#print axioms alphabetMinimumZero
end OrdinalProperties.Goodstein.Coded
