import StockD4TermSort
import StockD4OldRootSigned
import StockModelScopeChild

/-! Actual source-domain numerical gate for contextual old Plan keys.
It checks source syntax and genuine inference and the sorted nominal
overrides, independently of any old/new Plan or local Code201 result.
Root admission entails it. Child domain needs the actual opener equations. -/
set_option autoImplicit false
set_option warningAsError true
namespace Aperture.PRA.StockD4SourceLegal
open Bridge Code StockSponsor.PRA
open StockD4CodeHeader (and_eval eq_eval nz nz_eval)
open StockSponsor.Static.Occurrence (inputWord inferAt)
open StockSponsorSourceWordCheck (parsePR)
open StockSponsorOriginalRawProof (provesPR)
open StockModelRootCutBoundary (cfg)
open StockSponsorOriginalImageBase (rootAddress)
open StockD4TermSort (verifySort)
variable {M : Type} [Ops M] [Model M]

def scopeStep : PR 2 :=
  let entry := PR.proj 0
  pAnd (two verifySort (one first entry) (one second entry)) (.proj 1)

def scopeOk : PR 1 := two (foldrPR scopeStep) (.proj 0) (inc .zero)

def valid : PR 1 :=
  pAnd (pEq (one (parsePR .proof) (one first (.proj 0))) (inc .zero))
    (pAnd (nz inferAt.out.pr) (one scopeOk inputWord.second.second.out.pr))

theorem scope_ok_zero : at1 scopeOk (Z : M) = O := by
  unfold at1 scopeOk
  rw [twoE,Equations.proj,incE,Equations.zero]
  exact foldrM_Z _ _

theorem scope_ok_cons (s t g : M) :
    at1 scopeOk (consN (pairN s t) g) = O ↔ at2 verifySort s t = O ∧ at1 scopeOk g = O := by
  have main (l : M) : at1 scopeOk l = foldrM scopeStep l O := by
    unfold at1 scopeOk
    rw [twoE,Equations.proj,incE,Equations.zero]
    rfl
  rw [main,foldrM_cons,main]
  let z := foldrM scopeStep g O
  let v := push (pairN s t) (push z Fin.elim0)
  have v0 : v 0 = pairN s t := rfl
  have v1 : v 1 = z := rfl
  change eval scopeStep v = O ↔ _
  unfold scopeStep
  simp only [and_eval,twoE,oneE,Equations.proj,v0,v1,fE,gE,fstPair,sndPair]
  rfl

theorem actual (p c b : M) :
    at1 valid (pairN p (pairN c b)) = O ↔
      at1 (parsePR .proof) p = O ∧ at1 inferAt.out.pr (pairN p (pairN c b)) ≠ Z ∧ at1 scopeOk b = O := by
  let w := pairN p (pairN c b)
  let v := push w Fin.elim0
  have v0 : v 0 = w := rfl
  change eval valid v = O ↔ _
  unfold valid
  rw [and_eval,and_eval,eq_eval,nz_eval,oneE,oneE,oneE,Equations.proj,v0,fE,incE,Equations.zero]
  unfold w
  rw [fstPair]
  change _ ∧ _ ∧ at1 scopeOk (at1 inputWord.second.second.out.pr (pairN p (pairN c b))) = O ↔ _
  rw [StockD4OldRootSigned.s_eval]
  rfl

theorem original_root (p : M) (admit : at1 provesPR p = O) :
    at1 valid (at1 rootAddress (cfg p)) = O := by
  have r := StockModelRootPlanAt.rootAddress_exact (cfg p)
  rw [StockModelRootCutBoundary.root_id] at r
  have e := StockD4OldRootSigned.root_front p admit
  dsimp only at e
  rw [r] at e ⊢
  apply (actual _ _ _).mpr
  refine ⟨((provesPR_iff p).mp admit).1,?_,scope_ok_zero⟩
  rw [e]
  exact Equations.nz _

#print axioms scope_ok_cons
#print axioms original_root
end Aperture.PRA.StockD4SourceLegal
