import ArrowFloorUpper.PhysicalCPS
import InfinitaryTyped.Bound
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false
namespace Aperture.Graded.ArrowFloor.Infinitary
open Aperture.InfinitaryTyped
open Aperture.Tree Ordinal
open scoped Ordinal

abbrev KTy (h:Nat):Ty:=.arr (viewTy h) .o
abbrev ActionTy (h:Nat):Ty:=.arr (viewTy h) (.arr (KTy h) .o)
abbrev TView (Γ:List Ty)(h:Nat):Type:=Term Γ (viewTy h)
abbrev TCont (Γ:List Ty)(h:Nat):Type:=Term Γ (KTy h)

def tickT {Γ:List Ty}(t:Term Γ .o):Term Γ .o:=.node fun _=>t

def deadT {Γ:List Ty}:Term Γ .o:=tickT .leaf

def groundT {Γ:List Ty}{h:Nat}:TView Γ h→Term Γ .o:=
  match h with
  | 0=>id
  | _+1=>Term.fst

def groundOnlyT {Γ:List Ty}(h:Nat)(g:Term Γ .o):TView Γ h:=
  match h with
  | 0=>g
  | _+1=>.pair g (.lam (.lam deadT))

def callT {Γ:List Ty}{h:Nat}(v:TView Γ (h+1))(x:TView Γ h)(k:TCont Γ h):Term Γ .o:=
  .app (.app (.snd v) x) k

def castT {Γ:List Ty}: (h s t:Nat)→TView Γ s→TView Γ t
 | 0,_s,t,v=>groundOnlyT t (groundT v)
 | h+1,s+1,t+1,v=>.pair (groundT v) (.lam (.lam
    (tickT (callT (v.weaken.weaken) (castT h t s (.var (.succ .zero)))
      (.lam (tickT (.app (.var (.succ .zero)) (castT h s t (.var .zero)))))))))
 | _+1,0,t,v=>groundOnlyT t (groundT v)
 | _+1,_s+1,0,v=>groundT v

def installT {Γ:List Ty}(d:Nat):TView Γ (d+1)→TView Γ d:=castT d (d+1) d

def inspectT {Γ:List Ty}(d:Nat):TView Γ d→TView Γ (d+1):=castT d d (d+1)

def pickT {Γ:List Ty}{d:Nat}(l:List (TView Γ d))(k:TCont Γ d)(i:Nat):Term Γ .o:=
  match l[i]? with
  | none=>.leaf
  | some x=>.app k x

def buildT {Γ:List Ty}(d:Nat):Nat→List (TView Γ d)→TCont Γ d→Term Γ .o
 | 0,l,k=>.node fun a=>pickT l k (a%l.length)
 | n+1,l,k=>.node fun a=>match a%5 with
   | 0=>pickT l k (a/5%l.length)
   | 1=>.app k (installT d (.pair deadT (.lam (.lam
      (tickT (buildT d n ((.var (.succ .zero))::l.map (fun x=>x.weaken.weaken)) (.var .zero)))))))
   | 2=>buildT d n l (.lam (tickT (buildT d n (l.map (fun x=>x.weaken))
      (.lam (callT (inspectT d (.var (.succ .zero))) (.var .zero) k.weaken.weaken)))))
   | _=>.leaf

def loopT {Γ:List Ty}(d:Nat):Nat→TView Γ d→TView Γ d→TCont Γ d→Term Γ .o
 | 0,_,x,k=>tickT (.app k x)
 | n+1,f,x,k=>tickT (callT (inspectT d f) x (.lam (loopT d n f.weaken (.var .zero) k.weaken)))

def numeralT {Γ:List Ty}(d n:Nat):TView Γ d:=
  installT d (.pair deadT (.lam (.lam
    (tickT (.app (.var .zero) (installT d (.pair deadT (.lam (.lam
      (tickT (loopT d n (.var (.succ (.succ (.succ .zero)))) (.var (.succ .zero)) (.var .zero))))))))))))

def tagT {Γ:List Ty}(d:Nat)(f:TView Γ d):TView Γ d:=
  installT d (groundOnlyT (d+1) (tickT (.node fun n=>callT (inspectT d f) (numeralT d n)
    (.lam (groundT (.var .zero))))))

def dotT {Γ:List Ty}(d:Nat):TView Γ d:=
  installT d (.pair deadT (.lam (.lam (tickT (.app (.var .zero) (tagT d (.var (.succ .zero))))))))

def initialT (d:Nat):Term [] .o:=
  .app (.lam (.node fun n=>buildT d n [.var .zero] (.lam (groundT (.var .zero))))) (dotT d)

theorem tickEval {Γ}(t:Term Γ .o)(e:Aperture.InfinitaryTyped.Env Γ):(tickT t).eval e=tick (t.eval e):=rfl
theorem deadEval {Γ}(e:Aperture.InfinitaryTyped.Env Γ):(deadT : Term Γ .o).eval e=dead:=rfl
theorem groundEval {Γ h}(t:TView Γ h)(e:Aperture.InfinitaryTyped.Env Γ):(groundT t).eval e=ground (t.eval e):=by cases h <;>rfl
theorem groundOnlyEval {Γ}(h:Nat)(t:Term Γ .o)(e:Aperture.InfinitaryTyped.Env Γ):
    (groundOnlyT h t).eval e=groundOnly h (t.eval e):=by cases h <;>rfl
theorem callEval {Γ h}(f:TView Γ (h+1))(x:TView Γ h)(k:TCont Γ h)(e:Aperture.InfinitaryTyped.Env Γ):
    (callT f x k).eval e=call (f.eval e) (x.eval e) (k.eval e):=rfl

theorem weakenEval {Γ a b}(t:Term Γ a)(e:Aperture.InfinitaryTyped.Env Γ)(v:Aperture.InfinitaryTyped.Denote b):
    (t.weaken (b:=b)).eval (e.cons v)=t.eval e:=by
  rw [Term.weaken,Term.evalRename];rfl

theorem castEval {Γ}(h s t:Nat)(v:TView Γ s)(e:Aperture.InfinitaryTyped.Env Γ):
    (castT h s t v).eval e=castView h s t (v.eval e):=by
  induction h generalizing Γ s t with
  | zero=>simp only [castT,castView,groundOnlyEval,groundEval]
  | succ h ih=>
    cases s with
    | zero=>simp only [castT,castView,groundOnlyEval,groundEval]
    | succ s=>
      cases t with
      | zero=>exact groundEval v e
      | succ t=>
        simp only [castT,castView,Term.eval,groundEval]
        congr 1
        funext x k
        simp only [tickEval,callEval,ih,Term.eval,Aperture.InfinitaryTyped.Env.cons]
        rw [weakenEval,weakenEval]

theorem installEval {Γ}(d:Nat)(v:TView Γ (d+1))(e:Aperture.InfinitaryTyped.Env Γ):
    (installT d v).eval e=install d (v.eval e):=castEval d (d+1) d v e
theorem inspectEval {Γ}(d:Nat)(v:TView Γ d)(e:Aperture.InfinitaryTyped.Env Γ):
    (inspectT d v).eval e=inspect d (v.eval e):=castEval d d (d+1) v e

theorem pickEval {Γ d}(l:List (TView Γ d))(k:TCont Γ d)(i:Nat)(e:Aperture.InfinitaryTyped.Env Γ):
    (pickT l k i).eval e=(match (l.map (fun v=>v.eval e))[i]? with
      | none=>.leaf | some x=>k.eval e x):=by
  simp only [List.getElem?_map,pickT]
  cases l[i]? <;>rfl

theorem mapWeakenEval {Γ d b}(l:List (TView Γ d))(e:Aperture.InfinitaryTyped.Env Γ)(v:Aperture.InfinitaryTyped.Denote b):
    (l.map (fun x=>x.weaken (b:=b))).map (fun x=>x.eval (e.cons v))=
      l.map (fun x=>x.eval e):=by simp [List.map_map,Function.comp_def,weakenEval]

theorem buildEval {Γ}(d n:Nat)(l:List (TView Γ d))(k:TCont Γ d)(e:Aperture.InfinitaryTyped.Env Γ):
    (buildT d n l k).eval e=build d n (l.map (fun x=>x.eval e)) (k.eval e):=by
  induction n generalizing Γ with
  | zero=>
    simp only [buildT,Term.eval,build,List.length_map,pickEval]
    rfl
  | succ n ih=>
    simp only [buildT,Term.eval,build,List.length_map]
    congr 1
    funext a
    generalize a%5=j
    cases j with
    | zero=>exact pickEval l k _ e
    | succ j=>cases j with
      | zero=>
        change (k.eval e) (_ :View d) = (k.eval e) (install d (dead,fun x j=>tick (build d n (x::l.map (fun v=>v.eval e)) j)))
        apply congrArg (k.eval e)
        rw [installEval]
        apply congrArg (install d)
        apply Prod.ext
        · exact deadEval e
        · funext x c
          simp only [Term.eval,tickEval,ih,List.map_cons,Aperture.InfinitaryTyped.Env.cons,List.map_map,Function.comp_def,weakenEval]
      | succ j=>cases j with
        | zero=>
          simp only [Nat.zero_add]
          rw [ih]
          congr 1
          funext f
          simp only [Term.eval,tickEval,ih,mapWeakenEval]
          congr 1
          congr 1
          funext x
          simp only [callEval,inspectEval,Term.eval,Aperture.InfinitaryTyped.Env.cons,weakenEval]
        | succ j=>rfl

theorem loopEval {Γ}(d n:Nat)(f x:TView Γ d)(k:TCont Γ d)(e:Aperture.InfinitaryTyped.Env Γ):
    (loopT d n f x k).eval e=loop d n (f.eval e) (x.eval e) (k.eval e):=by
  induction n generalizing Γ with
  | zero=>rfl
  | succ n ih=>
    simp only [loopT,loop,tickEval,callEval,inspectEval,Term.eval]
    congr 2
    funext y
    simp only [ih,Term.eval,Aperture.InfinitaryTyped.Env.cons]
    rw [weakenEval,weakenEval]

theorem numeralEval {Γ}(d n:Nat)(e:Aperture.InfinitaryTyped.Env Γ):
    (numeralT (Γ:=Γ) d n).eval e=numeral d n:=by
  simp only [numeralT,numeral,installEval,Term.eval,deadEval]
  congr 1
  congr 1
  funext f k
  simp only [tickEval,Term.eval,Aperture.InfinitaryTyped.Env.cons,installEval,deadEval]
  congr 1
  congr 1
  congr 1
  congr 1
  funext x j
  simp only [tickEval,loopEval,Term.eval,Aperture.InfinitaryTyped.Env.cons]

theorem tagEval {Γ}(d:Nat)(f:TView Γ d)(e:Aperture.InfinitaryTyped.Env Γ):
    (tagT d f).eval e=tagView d (f.eval e):=by
  simp only [tagT,tagView,installEval,groundOnlyEval,tickEval,Term.eval,callEval,inspectEval,numeralEval,groundEval,Aperture.InfinitaryTyped.Env.cons]

theorem dotEval {Γ}(d:Nat)(e:Aperture.InfinitaryTyped.Env Γ):
    (dotT (Γ:=Γ) d).eval e=dot d:=by
  simp only [dotT,dot,installEval,Term.eval,deadEval,tickEval,Aperture.InfinitaryTyped.Env.cons,tagEval]

def emptyEnv:Aperture.InfinitaryTyped.Env []:=fun x=>nomatch x

theorem initialEval (d:Nat):(initialT d).eval emptyEnv=initialTree d:=by
  simp only [initialT,initialTree,Term.eval,dotEval,buildEval,List.map_cons,List.map_nil,groundEval,Aperture.InfinitaryTyped.Env.cons]

#print axioms initialEval
end Aperture.Graded.ArrowFloor.Infinitary
