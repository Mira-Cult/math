import StockD4SourceDownEigen
import StockD4SharedBoot

/-! The actual original occurrence atlas begins with no naming overrides
and eigen openings only introduce nominal atoms of their exact sort.
This is strictly narrower than SourceLegal's sorted object scope
test. Neither source words, historical Plan, nor Code201 are changed. -/
set_option autoImplicit false
set_option warningAsError true
namespace Aperture.PRA.StockD4NominalSourceLegal
open Bridge Code StockSponsor.PRA
open StockD4CodeHeader (and_eval eq_eval)
open StockD4OldRootSigned (s_eval)
open StockSponsor.Static.Occurrence (inputWord)
open StockSponsorOriginalImageBase (rootAddress)
open StockSponsorOriginalRawProof (provesPR)
open StockModelRootCutBoundary (cfg)
open StockModelSourceGrammar (Parsed)
open StockModelCompilerAtlas (askAt)
open StockWordFields (nth)
open StockIndexedUnifiedPRArithmetic (field)
variable {M : Type} [Ops M] [Model M]

def nominalCell : PR 1 :=
  let z := PR.proj 0
  let t := one second z
  pEq t (pNode2 0 (one first z) (field t 2))
def nominalStep : PR 2 := pAnd (one nominalCell (.proj 0)) (.proj 1)
def nominalScope : PR 1 := two (foldrPR nominalStep) (.proj 0) (inc .zero)
def valid : PR 1 := pAnd StockD4SourceLegal.valid
  (one nominalScope inputWord.second.second.out.pr)

theorem cell (s t : M) : at1 nominalCell (pairN s t) = O ↔ t = ePM s (fieldM t 2) := by
  let v := push (pairN s t) Fin.elim0
  have v0 : v 0 = pairN s t := rfl
  change eval nominalCell v = O ↔ _
  unfold nominalCell
  rw [eq_eval,pNode2E,fieldE]
  simp only [oneE,Equations.proj,v0,fE,gE,fstPair,sndPair] <;> rfl

theorem scope (b : M) : at1 nominalScope b = foldrM nominalStep b O := by
  unfold at1 nominalScope
  rw [twoE,Equations.proj,incE,Equations.zero] <;> rfl

theorem empty : at1 nominalScope (Z : M) = O := by
  rw [scope,foldrM_Z]

theorem cons_iff (s t b : M) :
    at1 nominalScope (consN (pairN s t) b) = O ↔
      t = ePM s (fieldM t 2) ∧ at1 nominalScope b = O := by
  rw [scope,foldrM_cons,scope]
  let w := foldrM nominalStep b O
  let v := push (pairN s t) (push w Fin.elim0)
  have v0 : v 0 = pairN s t := rfl
  have v1 : v 1 = w := rfl
  change eval nominalStep v = O ↔ _
  unfold nominalStep
  rw [and_eval,oneE,Equations.proj,Equations.proj,v0,v1]
  exact and_congr (cell s t) Iff.rfl

theorem extend (s n b : M) (old : at1 nominalScope b = O) :
    at1 nominalScope (consN (pairN s (ePM s n)) b) = O := by
  apply (cons_iff _ _ _).mpr
  refine ⟨?_,old⟩
  rw [show fieldM (ePM s n) 2 = n from fieldM_node2_2 _ _ _]

theorem actual (p c b : M) :
    at1 valid (pairN p (pairN c b)) = O ↔
      at1 StockD4SourceLegal.valid (pairN p (pairN c b)) = O ∧ at1 nominalScope b = O := by
  change eval valid (push (pairN p (pairN c b)) Fin.elim0) = O ↔ _
  unfold valid
  rw [and_eval,oneE]
  change _ ∧ at1 nominalScope (at1 inputWord.second.second.out.pr (pairN p (pairN c b))) = O ↔ _
  rw [s_eval] <;> rfl

theorem original (p : M) (admit : at1 provesPR p = O) : at1 valid (at1 rootAddress (cfg p)) = O := by
  have shape : at1 rootAddress (cfg p) = pairN p (pairN (nth (cfg p) 0) Z) := by
    rw [StockModelRootPlanAt.rootAddress_exact,StockModelRootCutBoundary.root_id]
  have old := StockD4SourceLegal.original_root p admit
  rw [shape] at old ⊢
  exact (actual _ _ _).mpr ⟨old,empty⟩

theorem nominal_down (p c b a x : M)
    (parse : Parsed .proof p) (closed : at1 nominalScope b = O) (bit : a = Z ∨ a = O)
    (asked : at2 askAt (pairN p (pairN c b)) a = S x) :
    at1 nominalScope (G (G x)) = O := by
  have eigen (j : Nat) (tag : head p = lit j) (allowed : j = 20 ∨ j = 22) :
      at1 nominalScope (G (G x)) = O := by
    obtain ⟨n,l,r⟩ := StockD4SourceDownEigen.args p c b j tag allowed
    rcases bit with az|ao
    · rw [az,l] at asked
      rw [← Equations.inj _ _ asked,sndPair,sndPair]
      exact extend _ _ _ closed
    · rw [ao,r] at asked
      exact False.elim (Equations.nz _ asked.symm)
  by_cases al : head p = lit 20
  · exact eigen 20 al (.inl rfl)
  · by_cases ex : head p = lit 22
    · exact eigen 22 ex (.inr rfl)
    · obtain ⟨_,_,_,_,_,e,_,_⟩ := StockD4SourceAsked.deck p c b a x parse ⟨al,ex⟩ bit asked
      rw [e,sndPair,sndPair]
      exact closed

theorem local_down (w x a : M) (parse : Parsed .proof (F w))
    (ok : at1 valid w = O) (bit : a = Z ∨ a = O) (asked : at2 askAt w a = S x) :
    at1 valid x = O := by
  let p := F w
  let c := F (G w)
  let b := G (G w)
  have e : pairN p (pairN c b) = w := by
    unfold p c b
    rw [StockPairRaw.pair_eta,StockPairRaw.pair_eta]
  have t := (actual p c b).mp (e.symm ▸ ok)
  have old := StockD4SourceDownEigen.local_down w x a parse (e ▸ t.1) bit asked
  have keep := nominal_down p c b a x parse t.2 bit (e.symm ▸ asked)
  have ex : pairN (F x) (pairN (F (G x)) (G (G x))) = x := by
    rw [StockPairRaw.pair_eta,StockPairRaw.pair_eta]
  exact ex ▸ (actual _ _ _).mpr ⟨ex.symm ▸ old,keep⟩

#print axioms cell
#print axioms original
#print axioms local_down
end Aperture.PRA.StockD4NominalSourceLegal
