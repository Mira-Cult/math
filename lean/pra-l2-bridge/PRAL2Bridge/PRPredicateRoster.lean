import PRAL2Bridge.PRAProgramsModelTransfer

/-! A finite roster of actual PR checks can be transferred through
literal PRA derivability to ordinary L2 graph judgments at once. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.ACA0.Context
open L2Logic.L2 PALogic.Spec.PA PALogic.PRRepresentation
open Aperture.Bridge
open Aperture.PRA
open Aperture.PRA.Object (Fm)
variable {T:L2Logic.L2.Form→Prop}{Γ:List L2Logic.L2.Form}

def predicateRoster {k:Nat} (fs:List (PR k))(g:PR k):Fm:=
  fs.foldr (fun f q=>.imp (predicateFormula f) q) (predicateFormula g)

theorem predicateRosterModel {k:Nat}{M:Type}[Ops M][Model M](fs:List (PR k))(g:PR k)(ν:Nat→M):
    (predicateRoster fs g).holds ν ↔ ((∀ f∈fs,eval f (fun i=>ν i.val)=O)→eval g (fun i=>ν i.val)=O):=by
  induction fs with
  | nil=>simp [predicateRoster,predicateFormula,programTm,Fm.holds,Aperture.PRA.Object.Tm.val,
      Aperture.PRA.Object.Tm.valSucc,Aperture.PRA.Object.Tm.valZero,O]
  | cons f fs ih=>
    change (predicateFormula f).holds ν → (predicateRoster fs g).holds ν ↔ _
    rw [ih]
    have hf:(predicateFormula f).holds ν↔eval f (fun i=>ν i.val)=O:=by
      simp [predicateFormula,programTm,Fm.holds,Aperture.PRA.Object.Tm.val,
        Aperture.PRA.Object.Tm.valSucc,Aperture.PRA.Object.Tm.valZero,O]
    rw [hf]
    constructor
    · intro h d;exact h (d f (by simp)) (fun q hq=>d q (by simp [hq]))
    · intro h hf hs
      apply h
      intro q hq
      rcases List.mem_cons.mp hq with rfl|e
      · exact hf
      · exact hs q e

theorem predicateRosterProof {k:Nat}(fs:List (PR k))(g:PR k)
    (law:∀ (M:Type)[Ops M][Model M],∀ xs:Fin k→M,
      (∀ f∈fs,eval f xs=O)→eval g xs=O):
    Aperture.PRA.Object.Derives Aperture.PRA.Object.plain [] (predicateRoster fs g):=by
  apply Aperture.PRA.Object.complete
  intro M _ _ _ ν _
  apply (predicateRosterModel fs g ν).mpr
  exact law M _

theorem dischargePredicateRoster {k:Nat}(fs:List (PR k))(g:PR k)(ts:Fin k→Term)
    (d:D T Γ (translate (envTerms ts) (predicateRoster fs g)))
    (hs:∀ f∈fs,D T Γ (graph f ts (.num 1))):
    D T Γ (graph g ts (.num 1)):=by
  induction fs with
  | nil=>exact (predicateRead g ts).mp d
  | cons f fs ih=>
    change D T Γ (.imp (translate (envTerms ts) (predicateFormula f))
      (translate (envTerms ts) (predicateRoster fs g))) at d
    exact ih (mp d ((predicateRead f ts).mpr (hs _ (by simp)))) (fun p hp=>hs p (by simp [hp]))

theorem graphFromModelPredicateRoster {k:Nat}(fs:List (PR k))(g:PR k)
    (law:∀ (M:Type)[Ops M][Model M],∀ xs:Fin k→M,
      (∀ f∈fs,eval f xs=O)→eval g xs=O)
    (ts:Fin k→Term)(hs:∀ f∈fs,D T Γ (graph f ts (.num 1))):
    D T Γ (graph g ts (.num 1)):=by
  have p:D T [] (translate (envTerms ts) (predicateRoster fs g)):=
    praLiteralTransfer (predicateRosterProof fs g law) (envTerms ts)
  exact dischargePredicateRoster fs g ts (weaken p (by simp)) hs

#print axioms predicateRosterProof
#print axioms graphFromModelPredicateRoster
end L2Logic.ACA0.Context
