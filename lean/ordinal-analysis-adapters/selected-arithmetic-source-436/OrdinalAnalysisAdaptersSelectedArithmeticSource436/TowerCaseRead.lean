import OrdinalAnalysisAdaptersSelectedArithmeticSource436.TowerSourceCases
import OrdinalAnalysisAdaptersSelectedArithmeticSource436.StreamBase
import L2Logic.PRGraphCompose

set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace OrdinalAnalysisAdaptersSelectedArithmeticSource436
open L2Logic.L2 L2Logic.ACA0.Context
open PALogic.Spec.PA (Term)
open PALogic.PRRepresentation
open Aperture.Bridge Aperture.Code
open Aperture.PRA.Object (Fm)
open OrdinalProperties.Goodstein.Coded OrdinalProperties.Goodstein.Model
open BeeperPA.Ordinal.Coding
open _root_.OrdinalAnalysisAdaptersSelectedArithmeticSource436.Stream
variable {T:Form→Prop}{Γ:List Form}

theorem numGraph {m:Nat}(c:Nat)(ts:Fin m→Term):D T Γ (graph (constant c) ts (.num c)):=by
 induction c with
 | zero=>exact eqRefl _
 | succ c ih=>exact graphCompIntro .succ (fun _=>constant c) ts (fun _=>.num c) (.num (c+1)) (fun _=>ih) (eqRefl _)

theorem domARead (j:Nat)(a b:Term):
 D T Γ (graph (domA j) (p2 a b) (.num 1))↔D T Γ (graph domainCode (p2 (.num j) a) (.num 1)):=by
 unfold domA two
 apply graphCompValues
 intro i
 refine Fin.cases (numGraph _ _) (fun z=>Fin.cases (eqRefl _) (fun k=>Fin.elim0 k) z) i

theorem domBRead (j:Nat)(a b:Term):
 D T Γ (graph (domB j) (p2 a b) (.num 1))↔D T Γ (graph domainCode (p2 (.num j) b) (.num 1)):=by
 unfold domB two
 apply graphCompValues
 intro i
 refine Fin.cases (numGraph _ _) (fun z=>Fin.cases (eqRefl _) (fun k=>Fin.elim0 k) z) i

theorem legalComparisonRead (j:Nat)(a b:Term)
 (h:D T Γ (graph (towerComparator j) (p2 a b) (.num 1)))
 (l:D T Γ (graph domainCode (p2 (.num j) a) (.num 1)))
 (r:D T Γ (graph domainCode (p2 (.num j) b) (.num 1))) :
 D T Γ (graph rawLess (p2 a b) (.num 1)):=by
 let ts:=p2 a b
 have proof:D T [] (translate (envTerms ts) (.imp (predicateFormula (towerComparator j)) (.imp (predicateFormula (domA j)) (.imp (predicateFormula (domB j)) (predicateFormula rawLess))))) :=
   praLiteralTransfer (legalComparison j) (envTerms ts)
 have h':= (predicateRead (towerComparator j) ts).mpr h
 have l':= (predicateRead (domA j) ts).mpr ((domARead j a b).mpr l)
 have r':= (predicateRead (domB j) ts).mpr ((domBRead j a b).mpr r)
 exact (predicateRead rawLess ts).mp (mp (mp (mp (weaken proof (by simp)) h') l') r')

theorem invalidRightRead (j:Nat)(a b:Term)
 (r:D T Γ (.neg (graph domainCode (p2 (.num j) b) (.num 1)))) :
 D T Γ (.imp (translate (envTerms (p2 a b)) (predicateFormula (domB j))) .bot):=by
 apply introImp
 let P:=translate (envTerms (p2 a b)) (predicateFormula (domB j))
 let Δ:=Γ++[P]
 have h:D T Δ P:=hyp (by simp [Δ])
 have d:=(domBRead j a b).mp ((predicateRead (domB j) (p2 a b)).mp h)
 exact mp (mp ((under T Δ).ex_falso _ _) (weaken r (by intro f hf;exact List.mem_append_left _ hf))) d

theorem invalidRetainRead (j:Nat)(a b:Term)
 (h:D T Γ (graph (towerComparator j) (p2 a b) (.num 1)))
 (r:D T Γ (.neg (graph domainCode (p2 (.num j) b) (.num 1)))) :
 D T Γ (.neg (graph domainCode (p2 (.num j) a) (.num 1))):=by
 let ts:=p2 a b
 have proof:=praLiteralTransfer (T:=T) (invalidComparisonRetainsInvalid j) (envTerms ts)
 change D T [] _ at proof
 have d: D T Γ (.imp (translate (envTerms ts) (predicateFormula (domA j))) .bot):=
   mp (mp (weaken proof (by simp)) ((predicateRead (towerComparator j) ts).mpr h)) (invalidRightRead j a b r)
 let P:=graph domainCode (p2 (.num j) a) (.num 1)
 have q:D T Γ (.imp P .bot):=by
   apply introImp
   let Δ:=Γ++[P]
   have p:D T Δ P:=hyp (by simp [Δ])
   exact mp (weaken d (by intro f hf;exact List.mem_append_left _ hf))
     ((predicateRead (domA j) ts).mpr ((domARead j a b).mpr p))
 exact mp ((under T Γ).contrapos q) (mp ((under T Γ).dni _) (eqRefl .zero))

theorem invalidNaturalRead (j:Nat)(a b:Term)
 (h:D T Γ (graph (towerComparator j) (p2 a b) (.num 1)))
 (r:D T Γ (.neg (graph domainCode (p2 (.num j) b) (.num 1)))) :
 D T Γ (.lt a b):=by
 let ts:=p2 a b
 have proof:=praLiteralTransfer (T:=T) (invalidComparisonNatural j) (envTerms ts)
 change D T [] _ at proof
 have d:D T Γ (translate (envTerms ts) (predicateFormula ltProgram)):=
   mp (mp (weaken proof (by simp)) ((predicateRead (towerComparator j) ts).mpr h)) (invalidRightRead j a b r)
 have q: D T Γ (graph ltProgram (p2 a b) (.num 1)):=(predicateRead ltProgram ts).mp d
 exact (ltProgramRead a b).mp q

#print axioms legalComparisonRead
#print axioms invalidRetainRead
#print axioms invalidNaturalRead
end OrdinalAnalysisAdaptersSelectedArithmeticSource436
