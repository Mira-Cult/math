import StockD4TermSort

/-! Exact one-step kernel proof for genuine nominal object witnesses.
No native decision on a giant packed word; the proof works on arbitrary
model sort/index and establishes the actual verifier returns 1. -/
set_option autoImplicit false
set_option warningAsError true
namespace Aperture.PRA.StockD4TermSortNominal
open Bridge Code StockSponsor.PRA
open StockD4TermSort (expandRequest expect obj accept fail walk powTwo budget initial verifySort)
open StockIndexedUnifiedPRScaffold (headPR tailPR)
open StockD4CodeHeader (and_eval eq_eval)
variable {M : Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable

theorem wantP (s n C : M) :
    at1 expandRequest (pairN (ePM s n) (pairN C (S (S s)))) = pairN O Z := by
  let w := ePM s n
  let req := pairN w (pairN C (S (S s)))
  let v := push req Fin.elim0
  have v0 : v 0 = req := rfl
  change eval expandRequest v = _
  unfold expandRequest
  rw [pMatchIte,oneE,Equations.proj,v0,fE,fstPair,
    show fieldM w 0 = lit 0 from fieldM_node2_0 0 s n,ite_eq_left rfl]
  simp only [chooseE,pAndE,pEqE,pNode2E,fieldE,oneE,Equations.proj,v0,
    fE,gE,incE,Equations.zero,obj,fail,accept,pairE,req,fstPair,sndPair]
  rw [show fieldM w 1 = s from fieldM_node2_1 0 s n,show fieldM w 2 = n from fieldM_node2_2 0 s n]
  have z : w = node2M 0 s n := rfl
  rw [ite_eq_left z,ite_eq_left rfl,ite_eq_left (And.intro rfl rfl),condNZ oneNeZero]
  rfl

theorem paused (g : M) : at1 walk (pairN Z g) = pairN Z g := by
  let v := push (pairN (Z : M) g) Fin.elim0
  have v0 : v 0 = pairN (Z : M) g := rfl
  change eval walk v = _
  unfold walk
  rw [chooseE,oneE,Equations.proj,v0,fE,fstPair,condZ]

theorem empty_done : at1 walk (pairN (O : M) Z) = pairN O Z := by
  let v := push (pairN (O : M) Z) Fin.elim0
  have v0 : v 0 = pairN (O : M) Z := rfl
  change eval walk v = _
  unfold walk
  rw [chooseE,oneE,Equations.proj,v0,fE,fstPair,condNZ oneNeZero,
    chooseE,oneE,Equations.proj,v0,gE,sndPair,condZ]

theorem consume (r g more : M) (ok : at1 expandRequest r = pairN O more) :
    at1 walk (pairN O (consN r g)) = pairN O (StockRawAppend.app more g) := by
  let v := push (pairN O (consN r g)) Fin.elim0
  have v0 : v 0 = pairN O (consN r g) := rfl
  change eval walk v = _
  unfold walk
  rw [chooseE,oneE,Equations.proj,v0,fE,fstPair,condNZ oneNeZero,chooseE,
    oneE,Equations.proj,v0,gE,sndPair,condNZ (show consN r g ≠ (Z : M) from Equations.nz _),chooseE]
  have ea : eval (one expandRequest (one pred (one headPR (one second (.proj 0))))) v = pairN O more := by
    rw [oneE,oneE,oneE,oneE,Equations.proj,v0,gE,sndPair,headPR_cons,predE,predS,ok]
  rw [oneE,ea,fE,fstPair,condNZ oneNeZero]
  unfold accept
  rw [pairE,incE,Equations.zero,twoE,oneE,ea,gE,sndPair,oneE,oneE,Equations.proj,v0,gE,sndPair,
    tailPR_cons,StockRawAppend.app_exact]
  rfl

theorem power_zero : at1 powTwo (Z : M) = O := by
  unfold at1 powTwo
  rw [Equations.recZ,incE,Equations.zero]
  rfl

theorem power_succ (a : M) :
    at1 powTwo (S a) = at1 powTwo a ⊕ₚ at1 powTwo a := by
  unfold at1 powTwo
  rw [Equations.recS,addE,Equations.proj]
  rfl

theorem enough (a : M) : (O : M) ≤ₚ at1 powTwo a := by
  refine Model.induction (fun x => (O : M) ≤ₚ at1 powTwo x) ?_ ?_ ?_ a
  · unfold LEq
    pra_matrix
  · rw [power_zero]; exact leR _
  · intro x ih
    rw [power_succ]
    exact leTrans ih (leParts _ _)

theorem visible (s n : M) : at2 verifySort s (ePM s n) = O := by
  let w := ePM s n
  let r := pairN w (pairN Z (S (S s)))
  let seed := pairN O (consN r Z)
  let steps := at1 powTwo (S w)
  have first : run walk O seed = pairN (O : M) Z := by
    change run walk (S Z) seed = _
    rw [runS,runZ]
    have e := consume r Z Z (wantP s n Z)
    rw [StockRawAppend.app_zero] at e
    exact e
  have fin : run walk steps seed = pairN (O : M) Z :=
    Aperture.PRA.pad first empty_done (enough (S w))
  let v := push s (push w Fin.elim0)
  have v0 : v 0 = s := rfl
  have v1 : v 1 = w := rfl
  have q : eval (two (iterate walk) (budget (.proj 1)) (initial (.proj 1) (obj (.proj 0)))) v =
      pairN O Z := by
    unfold budget initial accept expect obj
    simp only [twoE,oneE,incE,pairE,StockSponsor.PRA.pushE,Equations.zero,Equations.proj,v0,v1]
    exact fin
  change eval verifySort v = O
  unfold verifySort
  apply (and_eval _ _ _).mpr
  constructor
  · rw [oneE,q,fE,fstPair]
  · apply (eq_eval _ _ _).mpr
    rw [oneE,q,gE,sndPair,Equations.zero]

#print axioms wantP
#print axioms consume
#print axioms visible
end Aperture.PRA.StockD4TermSortNominal
