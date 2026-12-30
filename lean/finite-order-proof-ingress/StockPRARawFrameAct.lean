import StockPRARawFrameGo
import StockPRAStackShape

set_option autoImplicit false
set_option warningAsError true
namespace Aperture.PRA.StockRawFrameAct
open Bridge Code
open StockRawAppend (app app_zero app_cons)
open StockRawFrameGo (attach go_frame)
open StockStackGo (n0 n1 n2 unary_model)
open StockStackScore (node2_model node3_model)
open StockStackEffect (SafeOne roster roster_cons raw_effect)
open StockStackShape (unary_room binary_room)
open StockWordFields (match_model field_model tail_model push_model)
open StockIndexedUnifiedPRArithmetic (field)
open StockIndexedUnifiedPRScaffold (tailPR)
open StockPairRaw (cons_eta)
variable {M : Type} [Ops M] [Model M]

theorem head_app (d z : M) (n : d ≠ Z) : head (app d z) = head d := by
  conv => lhs; arg 1; arg 1; rw [← cons_eta d n]
  rw [app_cons,headCons]

theorem tail_app (d z : M) (n : d ≠ Z) : tail (app d z) = app (tail d) z := by
  conv => lhs; arg 1; arg 1; rw [← cons_eta d n]
  rw [app_cons,tailCons]

theorem n0_app (d z : M) (n : d ≠ Z) : n0 (app d z) = n0 d := head_app d z n

theorem n1_app (d z : M) (n : d ≠ Z) (m : tail d ≠ Z) :
    n1 (app d z) = n1 d := by
  change head (tail (app d z)) = head (tail d)
  rw [tail_app d z n,head_app (tail d) z m]

theorem tail2_app (d z : M) (n : d ≠ Z) (m : tail d ≠ Z) :
    tail (tail (app d z)) = app (tail (tail d)) z := by
  rw [tail_app d z n,tail_app (tail d) z m]

theorem act_frame {k l : Nat} (w r d : PR k) (v : Fin k → M)
    (w' r' d' : PR l) (v' : Fin l → M) (tailWork tailData : M)
    (hw : eval w' v' = eval w v)
    (hr : eval r' v' = app (eval r v) tailWork)
    (hd : eval d' v' = app (eval d v) tailData)
    (ok : SafeOne (consN (eval w v) (eval r v)) (eval d v)) :
    eval (StockSponsor.Number.act w' r' d') v' =
      attach (eval (StockSponsor.Number.act w r d) v) tailWork tailData := by
  unfold SafeOne at ok
  rw [roster_cons,raw_effect,condS,predS] at ok
  unfold StockSponsor.Number.act
  simp only [match_model]
  rw [hw]
  by_cases h0 : StockWordFields.nth (eval w v) 0 = lit 0
  · rw [ite_eq_left h0,ite_eq_left h0]
    exact go_frame (field w 1) (field w 2) r d v (field w' 1) (field w' 2) r' d' v'
      tailWork tailData (by simp only [field_model,hw]) (by simp only [field_model,hw]) hr hd
  rw [ite_eq_right h0,ite_eq_right h0]
  rw [ite_eq_right h0] at ok
  by_cases h1 : StockWordFields.nth (eval w v) 0 = lit 1
  · rw [ite_eq_left h1,ite_eq_left h1]
    rw [ite_eq_left h1] at ok
    obtain ⟨nz,nt,_⟩ := binary_room _ _ ok
    simp only [attach,pairE,push_model,node2_model,field_model,hr,hd,oneE,tail_model,n0_app _ _ nz,n1_app _ _ nz nt,tail2_app _ _ nz nt,fstPair,sndPair,app_cons]
  rw [ite_eq_right h1,ite_eq_right h1]
  rw [ite_eq_right h1] at ok
  by_cases h2 : StockWordFields.nth (eval w v) 0 = lit 2
  · rw [ite_eq_left h2,ite_eq_left h2]
    rw [ite_eq_left h2] at ok
    obtain ⟨nz,_⟩ := unary_room _ _ ok
    simp only [attach,pairE,push_model,node2_model,field_model,Equations.zero,hw,hr,hd,oneE,tail_model,n0_app _ _ nz,tail_app _ _ nz,fstPair,sndPair,app_cons]
  rw [ite_eq_right h2,ite_eq_right h2]
  rw [ite_eq_right h2] at ok
  by_cases h3 : StockWordFields.nth (eval w v) 0 = lit 3
  · rw [ite_eq_left h3,ite_eq_left h3]
    rw [ite_eq_left h3] at ok
    obtain ⟨nz,nt,_⟩ := binary_room _ _ ok
    simp only [attach,pairE,push_model,node2_model,field_model,Equations.zero,hw,hr,hd,oneE,tail_model,n0_app _ _ nz,n1_app _ _ nz nt,tail2_app _ _ nz nt,fstPair,sndPair,app_cons]
  rw [ite_eq_right h3,ite_eq_right h3]
  rw [ite_eq_right h3] at ok
  by_cases h4 : StockWordFields.nth (eval w v) 0 = lit 4
  · rw [ite_eq_left h4,ite_eq_left h4]
    rw [ite_eq_left h4] at ok
    obtain ⟨nz,_⟩ := unary_room _ _ ok
    simp only [attach,pairE,push_model,unary_model,field_model,hr,hd,oneE,tail_model,n0_app _ _ nz,tail_app _ _ nz,fstPair,sndPair,app_cons]
  rw [ite_eq_right h4,ite_eq_right h4]
  rw [ite_eq_right h4] at ok
  by_cases h5 : StockWordFields.nth (eval w v) 0 = lit 5
  · rw [ite_eq_left h5,ite_eq_left h5]
    rw [ite_eq_left h5] at ok
    obtain ⟨nz,nt,_⟩ := binary_room _ _ ok
    simp only [attach,pairE,push_model,node3_model,field_model,hw,hr,hd,oneE,tail_model,n0_app _ _ nz,n1_app _ _ nz nt,tail2_app _ _ nz nt,fstPair,sndPair,app_cons]
  rw [ite_eq_right h5,ite_eq_right h5]
  rw [ite_eq_right h5] at ok
  by_cases h6 : StockWordFields.nth (eval w v) 0 = lit 6
  · rw [ite_eq_left h6,ite_eq_left h6]
    rw [ite_eq_left h6] at ok
    obtain ⟨nz,nt,_⟩ := binary_room _ _ ok
    simp only [attach,pairE,push_model,node2_model,field_model,hr,hd,oneE,tail_model,n0_app _ _ nz,n1_app _ _ nz nt,tail2_app _ _ nz nt,fstPair,sndPair,app_cons]
  rw [ite_eq_right h6,ite_eq_right h6]
  rw [ite_eq_right h6] at ok
  obtain ⟨nz,_⟩ := unary_room _ _ ok
  simp only [attach,pairE,push_model,node2_model,field_model,hw,hr,hd,oneE,tail_model,
    n0_app _ _ nz,tail_app _ _ nz,fstPair,sndPair,app_cons]

theorem tick_frame (s w d : M) (live : F s ≠ Z) (h : SafeOne (F s) (G s)) :
    at1 StockSponsor.Number.tick (attach s w d) =
      attach (at1 StockSponsor.Number.tick s) w d := by
  let a := push s Fin.elim0
  let a' := push (attach s w d) Fin.elim0
  let b := one first (PR.proj (0 : Fin 1))
  let e := one second (PR.proj (0 : Fin 1))
  have equ (x : M) : eval b (push x Fin.elim0) = F x := by
    change eval (one first (.proj 0)) (push x Fin.elim0) = F x
    rw [oneE,Equations.proj]
    rfl
  have eqd (x : M) : eval e (push x Fin.elim0) = G x := by
    change eval (one second (.proj 0)) (push x Fin.elim0) = G x
    rw [oneE,Equations.proj]
    rfl
  have app_f : F (attach s w d) = app (F s) w := by rw [attach,fstPair]
  have app_g : G (attach s w d) = app (G s) d := by rw [attach,sndPair]
  have n : F (attach s w d) ≠ Z := by
    rw [app_f,← cons_eta (F s) live,app_cons]
    exact Equations.nz _
  have hd (x : M) : eval (field b 0) (push x Fin.elim0) = head (F x) := by
    rw [field_model,equ]
    rfl
  have tl (x : M) : eval (one tailPR b) (push x Fin.elim0) = tail (F x) := by
    rw [oneE,equ,tail_model]
  have same : eval (field b 0) a' = eval (field b 0) a := by
    change eval (field b 0) (push (attach s w d) Fin.elim0) = eval (field b 0) (push s Fin.elim0)
    rw [hd,hd,app_f,head_app _ _ live]
  have holds : SafeOne (consN (eval (field b 0) a) (eval (one tailPR b) a)) (eval e a) := by
    change SafeOne (consN (eval (field b 0) (push s Fin.elim0))
      (eval (one tailPR b) (push s Fin.elim0))) (eval e (push s Fin.elim0))
    rw [hd,tl,eqd,cons_eta (F s) live]
    exact h
  have fa : eval b a = F s := equ s
  have fb : eval b a' = F (attach s w d) := equ _
  change eval StockSponsor.Number.tick a' = attach (eval StockSponsor.Number.tick a) w d
  rw [StockSponsor.Number.tick,chooseE,chooseE,fb,fa,condNZ n,condNZ live]
  exact act_frame (field b 0) (one tailPR b) e a (field b 0) (one tailPR b) e a' w d same
    (by change eval (one tailPR b) (push (attach s w d) Fin.elim0) =
          app (eval (one tailPR b) (push s Fin.elim0)) w
        rw [tl,tl,app_f,tail_app _ _ live])
    (by change eval e (push (attach s w d) Fin.elim0) = app (eval e (push s Fin.elim0)) d
        rw [eqd,eqd,app_g]) holds

#print axioms act_frame
#print axioms tick_frame
end Aperture.PRA.StockRawFrameAct
