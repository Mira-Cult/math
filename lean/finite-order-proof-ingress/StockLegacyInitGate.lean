import StockLegacyRootCursor

set_option autoImplicit false
set_option warningAsError true
namespace Aperture.PRA.StockLegacyInitGate
open Bridge Code
open StockLegacyRootCursor (cmdPR framePR handlePR envPR pack mk)
open StockOriginalLaunchIngress (actual_root exact_closed)
open StockSponsorOriginalRawProof (provesPR)
open StockSponsor.Number (closedPR rootImagePR loadPR)
open StockIndexedSourcePRSupportRoot (supportRoot)
open StockWordFields (field_model push_model const_model nth tailN)
open StockIndexedUnifiedPRArithmetic (field)
variable {M : Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable

/-- The source id is taken from the Frame-indexed authored key, not
from a copied label or global parameter. -/
def idPR : PR 1 := field (field (field (.proj 0) 2) 2) 1

def initOkPR : PR 1 :=
  let w := PR.proj 0
  let id := one idPR w
  let yes := inc (.zero : PR 1)
  eqIf (one provesPR id) yes (eqIf w (one cmdPR id) yes .zero) .zero

/-- Independent initial price compiler: re-run exact original static
root image and load its Plan under its own seats. Fail closed outside
the exact original entry aperture. -/
def initPricePR : PR 1 :=
  let w := PR.proj 0
  let id := one idPR w
  let root := one supportRoot id
  let src := one rootImagePR root
  chooseZero (one initOkPR w) .zero (one loadPR src)

def vecM : List M → M
  | [] => Z
  | a::l => consN a (vecM l)

theorem packM {k : Nat} (xs : List (PR k)) (v : Fin k → M) :
    eval (pack xs) v = vecM (xs.map fun p => eval p v) := by
  induction xs with
  | nil => rw [pack,Equations.zero]; rfl
  | cons a r h => rw [pack,push_model,h]; rfl

theorem mkM {k : Nat} (tag : Nat) (xs : List (PR k)) (v : Fin k → M) :
    eval (mk tag xs) v = consN (lit tag) (vecM (xs.map fun p => eval p v)) := by
  unfold mk
  rw [push_model,const_model,packM]

theorem id_from_seed (p : M) : at1 idPR (at1 cmdPR p) = p := by
  change eval idPR (push (at1 cmdPR p) Fin.elim0) = p
  have qp : push (at1 cmdPR p) Fin.elim0 0 = at1 cmdPR p := rfl
  unfold idPR
  simp only [field_model,Equations.proj,qp]
  change StockWordFields.nth (StockWordFields.nth (StockWordFields.nth (at1 cmdPR p) 2) 2) 1 = p
  let v := push p Fin.elim0
  have outer : at1 cmdPR p = consN (lit 85)
      (consN (eval framePR v) (consN (eval (mk 33 [framePR,handlePR]) v) (consN (eval envPR v) Z))) := by
    change eval cmdPR v = _
    rw [cmdPR,mkM]
    rfl
  have code : eval (mk 33 [framePR,handlePR]) v =
      consN (lit 33) (consN (eval framePR v) (consN (eval handlePR v) Z)) := by
    rw [mkM]
    rfl
  have handle : eval handlePR v = consN (lit 136) (consN p (consN Z (consN (eval framePR v) Z))) := by
    rw [handlePR,mkM]
    simp only [List.map_cons,List.map_nil,vecM,Equations.proj,Equations.zero,v]
    rfl
  rw [outer]
  have drop2 (a b c r : M) :
      StockWordFields.nth (consN a (consN b (consN c r))) 2 = c := by
    simp [StockWordFields.nth,StockWordFields.tailN,headCons,tailCons]
  have drop1 (a b r : M) :
      StockWordFields.nth (consN a (consN b r)) 1 = b := by
    simp [StockWordFields.nth,StockWordFields.tailN,headCons,tailCons]
  rw [drop2,code,drop2,handle,drop1]

theorem check_init (c : M) :
    at1 initOkPR c = O ↔ at1 provesPR (at1 idPR c) = O ∧ c = at1 cmdPR (at1 idPR c) := by
  let v := push c Fin.elim0
  have p0 : v 0 = c := rfl
  change eval initOkPR v = O ↔ _
  unfold initOkPR
  have auth : eval (one provesPR (one idPR (.proj 0))) v = at1 provesPR (at1 idPR c) := by
    rw [oneE,oneE,Equations.proj,p0]
  have price : eval (one cmdPR (one idPR (.proj 0))) v = at1 cmdPR (at1 idPR c) := by
    rw [oneE,oneE,Equations.proj,p0]
  have yesVal : eval (inc (.zero : PR 1)) v = O := by rw [incE,Equations.zero]; rfl
  by_cases h : at1 provesPR (at1 idPR c) = O
  · have e : eval (Aperture.Code.one provesPR (Aperture.Code.one idPR (.proj 0))) v =
        eval (inc (.zero : PR 1)) v := by rw [auth,yesVal,h]
    rw [eqIfSame _ _ _ _ _ e]
    by_cases q : c = at1 cmdPR (at1 idPR c)
    · have e : eval (PR.proj 0) v = eval (Aperture.Code.one cmdPR (Aperture.Code.one idPR (.proj 0))) v := by
        rw [Equations.proj,p0,price]
        exact q
      rw [eqIfSame _ _ _ _ _ e,yesVal]
      exact ⟨fun _ => ⟨h,q⟩,fun _ => rfl⟩
    · have e : eval (PR.proj 0) v ≠ eval (Aperture.Code.one cmdPR (Aperture.Code.one idPR (.proj 0))) v := by
        rw [Equations.proj,p0,price]; exact q
      rw [eqIfDiff _ _ _ _ _ e,Equations.zero]
      exact ⟨fun e => False.elim (Equations.nz _ e.symm),fun t => False.elim (q t.2)⟩
  · have e : eval (Aperture.Code.one provesPR (Aperture.Code.one idPR (.proj 0))) v ≠
        eval (inc (.zero : PR 1)) v := by rw [auth,yesVal]; exact h
    rw [eqIfDiff _ _ _ _ _ e,Equations.zero]
    exact ⟨fun e => False.elim (Equations.nz _ e.symm),fun t => False.elim (h t.1)⟩

theorem quote_init (c : M) (ok : at1 initOkPR c = O) :
    at1 initPricePR c = at1 loadPR (at1 rootImagePR (at1 supportRoot (at1 idPR c))) := by
  let v := push c Fin.elim0
  have p0 : v 0 = c := rfl
  have allowed : eval (one initOkPR (.proj 0)) v = O := by
    rw [oneE,Equations.proj,p0]
    exact ok
  have source : eval (one rootImagePR (one supportRoot (one idPR (.proj 0)))) v =
      at1 rootImagePR (at1 supportRoot (at1 idPR c)) := by
    rw [oneE,oneE,oneE,Equations.proj,p0]
  change eval initPricePR v = _
  unfold initPricePR
  have nonzero : (O : M) ≠ Z := Equations.nz _
  rw [chooseE, allowed, condNZ nonzero,oneE,source]

theorem initial_ok (p : M) (admitted : at1 provesPR p = O) : at1 initOkPR (at1 cmdPR p) = O := by
  rw [check_init,id_from_seed]
  exact ⟨admitted,rfl⟩

theorem initial_price (p : M) (admitted : at1 provesPR p = O) :
    at1 initPricePR (at1 cmdPR p) = at1 closedPR p := by
  rw [quote_init _ (initial_ok p admitted),id_from_seed,actual_root,exact_closed p admitted]

theorem reverse_init (c : M) (ok : at1 initOkPR c = O) :
    at1 initPricePR c = at1 closedPR (at1 idPR c) := by
  obtain ⟨good,_⟩ := (check_init c).mp ok
  rw [quote_init c ok,actual_root,exact_closed _ good]

theorem equalEval {k : Nat} (a b l r : PR k) (v : Fin k → M) :
    eval (eqIf a b l r) v = if eval a v = eval b v then eval l v else eval r v := by
  classical
  by_cases h : eval a v = eval b v
  · rw [eqIfSame _ _ _ _ _ h,ite_eq_left h]
  · rw [eqIfDiff _ _ _ _ _ h,ite_eq_right h]

theorem init_flag_binary (c : M) : at1 initOkPR c = O ∨ at1 initOkPR c = Z := by
  let v := push c Fin.elim0
  change eval initOkPR v = O ∨ eval initOkPR v = Z
  unfold initOkPR
  simp only [equalEval,incE,Equations.zero]
  by_cases h : eval (one provesPR (one idPR (.proj 0))) v = S Z
  · rw [ite_eq_left h]
    by_cases g : eval (.proj 0) v = eval (one cmdPR (one idPR (.proj 0))) v
    · rw [ite_eq_left g]; exact .inl rfl
    · rw [ite_eq_right g]; exact .inr rfl
  · rw [ite_eq_right h]; exact .inr rfl

theorem noncanonical_refused (c : M) (bad : c ≠ at1 cmdPR (at1 idPR c)) :
    at1 initOkPR c = Z ∧ at1 initPricePR c = Z := by
  have z := (init_flag_binary c).resolve_left (fun h => bad ((check_init c).mp h).2)
  refine ⟨z,?_⟩
  let v := push c Fin.elim0
  have i0 : v 0 = c := rfl
  change eval initPricePR v = Z
  unfold initPricePR
  rw [chooseE,oneE,Equations.proj,i0,z,condZ,Equations.zero]

#print axioms noncanonical_refused

#print axioms id_from_seed
#print axioms initial_ok
#print axioms initial_price
#print axioms reverse_init
end Aperture.PRA.StockLegacyInitGate

