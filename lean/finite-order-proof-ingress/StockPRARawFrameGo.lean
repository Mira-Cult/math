import StockPRARawAppend
import StockPRAStackGo

set_option autoImplicit false
set_option warningAsError true
namespace Aperture.PRA.StockRawFrameGo
open Bridge Code
open StockRawAppend (app app_zero app_cons value_model)
open StockStackGo (f_ite unary_model n0)
open StockStackScore (node2_model)
open StockWordFields (match_model field_model tail_model push_model const_model)
open StockIndexedSourcePRSubst (four)
variable {M : Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable

omit [Model M] in
theorem g_ite (c : Prop) [Decidable c] (x y : M) :
    G (if c then x else y) = if c then G x else G y := by
  by_cases h : c <;> simp only [h,ite_true,ite_false]

theorem fourEval {k : Nat} (u : PR 4) (f g h j : PR k) (a : Fin k → M) :
    eval (four u f g h j) a =
      eval u (push (eval f a) (push (eval g a) (push (eval h a) (push (eval j a) Fin.elim0)))) := by
  unfold four
  rw [Equations.comp]
  congr 1
  funext i
  refine Fin.cases rfl ?_ i
  intro i
  refine Fin.cases rfl ?_ i
  intro i
  refine Fin.cases rfl ?_ i
  intro i
  refine Fin.cases rfl ?_ i
  intro i
  exact Fin.elim0 i

def select2 : PR 2 := StockSponsor.Number.selectRows (.proj 0) (.proj 1)

theorem select_model {k : Nat} (x g : PR k) (a : Fin k → M) :
    eval (StockSponsor.Number.selectRows x g) a = at2 select2 (eval x a) (eval g a) := by
  let v := push (eval x a) (push (eval g a) Fin.elim0)
  have p0 : v 0 = eval x a := rfl
  have p1 : v 1 = eval g a := rfl
  change _ = eval select2 v
  unfold select2
  simp only [StockSponsor.Number.selectRows,fourEval,oneE,Equations.proj,p0,p1]

def attach (s w d : M) := pairN (app (F s) w) (app (G s) d)

theorem go_frame {k l : Nat} (x g r d : PR k) (v : Fin k → M)
    (x' g' r' d' : PR l) (v' : Fin l → M) (tailWork tailData : M)
    (hx : eval x' v' = eval x v) (hg : eval g' v' = eval g v)
    (hr : eval r' v' = app (eval r v) tailWork)
    (hd : eval d' v' = app (eval d v) tailData) :
    eval (StockSponsor.Number.go x' g' r' d') v' =
      attach (eval (StockSponsor.Number.go x g r d) v) tailWork tailData := by
  unfold attach StockSponsor.Number.go
  simp only [match_model,pairE,push_model,node2_model,unary_model,field_model,tail_model,
    oneE,Equations.zero,const_model,f_ite,g_ite,fstPair,sndPair,select_model,value_model,
    hx,hg,hr,hd]
  by_cases h0 : StockWordFields.nth (eval x v) 0 = lit 0
  · simp only [h0,ite_true,app_cons]
  simp only [h0,ite_false]
  by_cases h1 : StockWordFields.nth (eval x v) 0 = lit 1
  · simp only [h1,ite_true,app_cons]
  simp only [h1,ite_false]
  by_cases h2 : StockWordFields.nth (eval x v) 0 = lit 2
  · simp only [h2,ite_true,app_cons]
  simp only [h2,ite_false]
  by_cases h3 : StockWordFields.nth (eval x v) 0 = lit 3
  · simp only [h3,ite_true,app_cons]
  simp only [h3,ite_false]
  by_cases h4 : StockWordFields.nth (eval x v) 0 = lit 4
  · simp only [h4,ite_true,app_cons]
  simp only [h4,ite_false]
  by_cases h5 : StockWordFields.nth (eval x v) 0 = lit 5
  · simp only [h5,ite_true,app_cons]
  simp only [h5,ite_false]
  by_cases h6 : StockWordFields.nth (eval x v) 0 = lit 6
  · simp only [h6,ite_true,app_cons]
  simp only [h6,ite_false]
  by_cases h7 : StockWordFields.nth (eval x v) 0 = lit 7
  · simp only [h7,ite_true,app_cons]
  simp only [h7,ite_false]
  by_cases h8 : StockWordFields.nth (eval x v) 0 = lit 8
  · simp only [h8,ite_true,app_cons]
  simp only [h8,ite_false]
  by_cases h9 : StockWordFields.nth (eval x v) 0 = lit 9
  · simp only [h9,ite_true,app_cons]
  simp only [h9,ite_false]
  by_cases h10 : StockWordFields.nth (eval x v) 0 = lit 10
  · simp only [h10,ite_true,app_cons]
  simp only [h10,ite_false]
  by_cases h11 : StockWordFields.nth (eval x v) 0 = lit 11
  · simp only [h11,ite_true,app_cons]
  simp only [h11,ite_false]
  by_cases ht : StockWordFields.nth (StockWordFields.nth (eval g v) 0) 0 = lit 1
  · simp only [ht,ite_true,app_cons]
  · simp only [ht,ite_false,app_cons]

#print axioms go_frame
end Aperture.PRA.StockRawFrameGo
