import StockD4CodeSigned

/-! Exact bounded check for ordered Thin selectors in every PRA model.
Indices stay positional and repeated values cannot authorize a different row. -/
set_option autoImplicit false
set_option warningAsError true
namespace Aperture.PRA.StockD4CodeThin
open Bridge Code
open StockSponsor.PRA
open StockD4CodeHeader (frame plan instr and_eval eq_eval childCheck)
open StockD4CodeBasic (f p sel reserve)
open StockD4CodeSigned (vals fields sel_eval childGood child_val)
open StockIndexedUnifiedPRArithmetic (field)
open StockIndexedUnifiedPRScaffold (valuePR)
open StockIndexedUnifiedPRRawRoles (lenPR)
open StockSponsor.Number (selectRows)
variable {M : Type} [Ops M] [Model M]

private theorem antisymm {a b : M} (xy : a ≤ₚ b) (yx : b ≤ₚ a) : a = b := by
  by_cases z : b ⊖ₚ a = Z
  · have e := invSub a b xy
    rwa [z,addZ] at e
  · have e := invSub a b xy
    rw [← pos z,addS] at e
    have s : S a ≤ₚ b := by rw [← e]; exact leSucc (leParts _ _)
    exact False.elim (notLT a (leTrans s yx))

theorem nth_zero (q : PR 2) (env j n : M) (lt : j <ₚ n)
    (h : at2 (firstBadPR q) n env = Z) : at2 q j env = Z := by
  refine Model.induction (fun k => j <ₚ k → at2 (firstBadPR q) k env = Z → at2 q j env = Z) ?_ ?_ ?_ n lt h
  · unfold LTh LEq
    pra_matrix
  · intro hlt _
    exact False.elim (noSuccZ _ hlt)
  · intro k ih hlt hk
    rw [firstBad_S] at hk
    have p : at2 (firstBadPR q) k env = Z := by
      by_cases q : at2 (firstBadPR q) k env = Z
      · exact q
      · rw [condNZ q] at hk; exact False.elim (q hk)
    rw [p,condZ] at hk
    by_cases eq : j = k
    · rw [eq]
      by_cases n : at2 q k env = Z
      · exact n
      · rw [condNZ n] at hk; exact False.elim (Equations.nz _ hk)
    · rcases leOrLt (S j) k with low|other
      · exact ih low p
      · exact False.elim (eq (antisymm (lePred hlt) (lePred other)))

theorem none_iff (q : PR 2) (env n : M) :
    at2 (firstBadPR q) n env = Z ↔ ∀ j : M, j <ₚ n → at2 q j env = Z := by
  refine ⟨fun z j lt => nth_zero q env j n lt z,?_⟩
  intro all
  refine Model.induction (fun k => k ≤ₚ n → at2 (firstBadPR q) k env = Z) ?_ ?_ ?_ n (leR _)
  · unfold LEq
    pra_matrix
  · intro _
    exact firstBad_Z q env
  · intro k ih h
    rw [firstBad_S,ih (leTrans (leStep _) h),condZ,all k h,condZ]

def fit : PR 2 :=
  let j := PR.proj 0
  let e := PR.proj 1
  chooseZero (sub (inc (valuePR j (one first e))) (one lenPR (one Code.second e))) .zero (inc .zero)

def routeCheck (is f : PR 2) : PR 2 :=
  pEq (two (firstBadPR fit) (one lenPR is) (pair is f)) .zero

theorem fit_eval (i is F : M) :
    at2 fit i (pairN is F) = Z ↔ valAtM i is <ₚ at1 lenPR F := by
  let v := push i (push (pairN is F) Fin.elim0)
  have v0 : v 0 = i := rfl
  have v1 : v 1 = pairN is F := rfl
  change eval fit v = Z ↔ _
  unfold fit
  rw [chooseE,subE,incE,StockRawAppend.value_model,oneE,oneE,oneE,Equations.proj,Equations.proj,v0,v1,
    fE,gE,fstPair,sndPair,Equations.zero,incE,Equations.zero]
  change cond (S (valAtM i is) ⊖ₚ at1 lenPR F) Z O = Z ↔ _
  by_cases h : valAtM i is <ₚ at1 lenPR F
  · rw [show S (valAtM i is) ⊖ₚ at1 lenPR F = Z from h,condZ]
    exact ⟨fun _ => h,fun _ => rfl⟩
  · rw [condNZ h]
    exact ⟨fun e => False.elim (Equations.nz _ e),fun e => False.elim (h e)⟩

theorem route_eval (is f : PR 2) (v : Fin 2 → M) :
    eval (routeCheck is f) v = O ↔
      ∀ j : M, j <ₚ at1 lenPR (eval is v) → valAtM j (eval is v) <ₚ at1 lenPR (eval f v) := by
  rw [routeCheck,eq_eval,twoE,oneE,pairE,Equations.zero,none_iff]
  exact ⟨fun h j lt => (fit_eval _ _ _).mp (h j lt),fun h j lt => (fit_eval _ _ _).mpr (h j lt)⟩

def thin : PR 2 :=
  let is := sel 1; let D := sel 2; let c := sel 3
  pAnd (routeCheck is f) (pAnd (pEq (selectRows is f) D)
    (pAnd (childCheck c D) (pEq p (reserve (pNode2 11 is (field c 2))))))

theorem thin_eval (step : PR 2) (w : M) :
    let is := fieldM (instr w) 1
    let D := fieldM (instr w) 2
    let c := fieldM (instr w) 3
    eval thin (vals step w) = O ↔
    (∀ j : M, j <ₚ at1 lenPR is → valAtM j is <ₚ at1 lenPR (frame w)) ∧
    selectRowsM is (frame w) = D ∧ childGood step w D c ∧ plan w = thinM is (plan c) := by
  dsimp only
  unfold thin
  rw [and_eval,and_eval,and_eval,route_eval,eq_eval,child_val,eq_eval,selectRowsE]
  simp only [sel_eval,(fields step w).2.1,(fields step w).2.2.1,reserve,pNode1E,pNode2E,fieldE]
  rfl

#print axioms none_iff
#print axioms thin_eval
end Aperture.PRA.StockD4CodeThin
