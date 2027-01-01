import ArithmeticHenkin.DefinableSoundness
import ModeAcaPredicate

/-! Semantics of the actual original scoped ACA preprocessor calculus
on arbitrary arithmetic models and definable subset carriers. -/
set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace Subclock.Deduction.Model
open L2Logic.ACA0.DefinableSets
variable {M : Type} (A : Arithmetic M) {P Q : M→Prop}
variable {n m r s : Nat}

def expression : N n→Expr M n
  | .atN i=>.at i
  | .zero=>.zero
  | .succ t=>.succ (expression t)
  | .add t u=>.add (expression t) (expression u)
  | .mul t u=>.mul (expression t) (expression u)

def eval (t : N n) (a : Fin n→M) : M:=(expression t).eval A a

def truth : {n r:Nat}→F n r→(Fin n→M)→(Fin r→DSet A P Q)→Prop
  | _,_,.bot,_,_=>False
  | _,_,.eq t u,a,_=>eval A t a=eval A u a
  | _,_,.same X Y,_,b=>b X=b Y
  | _,_,.bit t X,a,b=>(b X).val (eval A t a)
  | _,_,.neg p,a,b=>¬truth p a b
  | _,_,.imp p q,a,b=>truth p a b→truth q a b
  | _,_,.and p q,a,b=>truth p a b∧truth q a b
  | _,_,.or p q,a,b=>truth p a b∨truth q a b
  | _,_,.allN p,a,b=>∀ v,truth p (Fin.cases v a) b
  | _,_,.exN p,a,b=>∃ v,truth p (Fin.cases v a) b
  | _,_,.allR p,a,b=>∀ S:DSet A P Q,truth p a (Fin.cases S b)
  | _,_,.exR p,a,b=>∃ S:DSet A P Q,truth p a (Fin.cases S b)

theorem evalRun (t:N n)(h:Num n m)(a:Fin m→M):
    eval A (t.run h) a=eval A t (fun i=>eval A (h i) a):=by
  induction t with
  | atN | zero=>rfl
  | succ t ih=>change A.succ (eval A (t.run h) a)=A.succ (eval A t _);rw [ih]
  | add t u ih jh=>change A.add (eval A (t.run h) a) (eval A (u.run h) a)=A.add (eval A t _) (eval A u _);rw [ih,jh]
  | mul t u ih jh=>change A.mul (eval A (t.run h) a) (eval A (u.run h) a)=A.mul (eval A t _) (eval A u _);rw [ih,jh]

theorem evalWeak (t:N n)(a:Fin n→M)(v:M):
    eval A t.num (Fin.cases v a)=eval A t a:=by
  rw [N.num,evalRun]
  rfl

theorem evalPush (h:Num n m)(a:Fin m→M)(v:M):
    (fun i=>eval A (up h i) (Fin.cases v a))=Fin.cases v (fun i=>eval A (h i) a):=by
  funext i
  cases i using Fin.cases with
  | zero=>rfl
  | succ i=>exact evalWeak A (h i) a v

theorem setPush (f:Sets r s)(b:Fin s→DSet A P Q)(S:DSet A P Q):
    (fun i=>Fin.cases S b (liftS f i))=Fin.cases S (fun i=>b (f i)):=by
  funext i;cases i using Fin.cases <;> rfl

theorem truthRun (p:F n r)(h:Num n m)(f:Sets r s)(a:Fin m→M)(b:Fin s→DSet A P Q):
    truth A (p.run h f) a b↔truth A p (fun i=>eval A (h i) a) (fun i=>b (f i)):=by
  induction p generalizing m s with
  | bot | same=>rfl
  | eq | bit=>simp only [F.run,truth,evalRun]
  | neg p ih=>simp only [F.run,truth,ih]
  | imp p q ih jh | and p q ih jh | or p q ih jh=>simp only [F.run,truth,ih,jh]
  | allN p ih | exN p ih=>
    simp only [F.run,truth,ih,evalPush]
  | allR p ih | exR p ih=>
    simp only [F.run,truth,ih,setPush]

theorem truthWeakNum (p:F n r)(a:Fin n→M)(b:Fin r→DSet A P Q)(v:M):
    truth A p.num (Fin.cases v a) b↔truth A p a b:=by
  rw [F.num,truthRun]
  rfl
theorem truthWeakSet (p:F n r)(a:Fin n→M)(b:Fin r→DSet A P Q)(S:DSet A P Q):
    truth A p.real a (Fin.cases S b)↔truth A p a b:=by
  rw [F.real,truthRun]
  rfl
theorem truthInstNum (p:F (n+1) r)(t:N n)(a:Fin n→M)(b:Fin r→DSet A P Q):
    truth A (p.sub t) a b↔truth A p (Fin.cases (eval A t a) a) b:=by
  rw [F.sub,truthRun]
  have h:(fun i=>eval A (put t i) a)=Fin.cases (eval A t a) a:=by
    funext i;cases i using Fin.cases <;> rfl
  rw [h]
  rfl

theorem defConst {n:Nat}(z:Prop):Def A P Q n (fun _=>z):=by
  classical
  by_cases h:z
  · have e:(fun _ : Fin n→M=>z)=fun _=>A.zero=A.zero:=by ext a;exact ⟨fun _=>rfl,fun _=>h⟩
    rw [e];exact Def.eq .zero .zero
  · have e:(fun _ : Fin n→M=>z)=fun _=>¬A.zero=A.zero:=by ext a;exact ⟨fun h'=>False.elim (h h'),fun h'=>False.elim (h' rfl)⟩
    rw [e];exact Def.neg (Def.eq .zero .zero)

theorem defAnd {p q:(Fin n→M)→Prop}(hp:Def A P Q n p)(hq:Def A P Q n q):
    Def A P Q n (fun a=>p a∧q a):=by
  have e:(fun a=>p a∧q a)=fun a=>¬(p a→¬q a):=by
    funext a
    apply propext
    classical
    exact ⟨fun h f=>f h.1 h.2,fun h=>⟨Classical.byContradiction fun np=>h (fun hp=>False.elim (np hp)),Classical.byContradiction fun nq=>h (fun _=>nq)⟩⟩
  rw [e];exact Def.neg (Def.imp hp (Def.neg hq))
theorem defOr {p q:(Fin n→M)→Prop}(hp:Def A P Q n p)(hq:Def A P Q n q):
    Def A P Q n (fun a=>p a∨q a):=by
  have e:(fun a=>p a∨q a)=fun a=>¬p a→q a:=by
    funext a
    apply propext
    classical
    exact ⟨fun h np=>h.elim (fun hp=>False.elim (np hp)) id,fun h=>if hp:p a then .inl hp else .inr (h hp)⟩
  rw [e];exact Def.imp (Def.neg hp) hq
theorem defExists {p:(Fin (n+1)→M)→Prop}(hp:Def A P Q (n+1) p):
    Def A P Q n (fun a=>∃ v,p (Fin.cases v a)):=by
  have e:(fun a=>∃ v,p (Fin.cases v a))=fun a=>¬∀ v,¬p (Fin.cases v a):=by
    funext a
    apply propext
    constructor
    · rintro ⟨v,h⟩ f; exact f v h
    · intro h;exact Classical.byContradiction fun hn=>h (fun v hv=>hn ⟨v,hv⟩)
  rw [e];exact Def.neg (Def.all (Def.neg hp))

theorem bumpZero {d:Nat}(h:setBump d=0):d=0:=by
  unfold setBump at h;split at h <;> omega

theorem flatDef (p:F n r)(h:p.setDegree=0)(b:Fin r→DSet A P Q):
    Def A P Q n (fun a=>truth A p a b):=by
  induction p with
  | bot=>exact defConst A False
  | same X Y=>exact defConst A (b X=b Y)
  | eq t u=>exact Def.eq (expression t) (expression u)
  | bit t X=>exact Def.subst (fun _=>expression t) (b X).property
  | neg p ih=>exact Def.neg (ih (bumpZero h) b)
  | imp p q ih jh | and p q ih jh | or p q ih jh =>
    have e:=bumpZero h
    have ep:p.setDegree=0:=by omega
    have eq:q.setDegree=0:=by omega
    first | exact Def.imp (ih ep b) (jh eq b) | exact defAnd A (ih ep b) (jh eq b) | exact defOr A (ih ep b) (jh eq b)
  | allN p ih=>exact Def.all (ih (bumpZero h) b)
  | exN p ih=>exact defExists A (ih (bumpZero h) b)
  | allR p | exR p=>simp [F.setDegree] at h

def predValue (p:APred n r)(a:Fin n→M)(b:Fin r→DSet A P Q):DSet A P Q:=
  ⟨fun v=>truth A p.body (Fin.cases v a) b,by
    let ts : Fin (n+1)→Expr M 1:=Fin.cases (.at 0) (fun i=>.constant (a i))
    have e:(fun z:Fin 1→M=>fun i=>(ts i).eval A z)=fun z=>Fin.cases (z 0) a:=by
      funext z i;cases i using Fin.cases <;> rfl
    have h:=Def.subst ts (flatDef A p.body p.flat b)
    change Def A P Q 1 (fun z=>truth A p.body (fun i=>(ts i).eval A z) b) at h
    rw [show (fun z=>truth A p.body (fun i=>(ts i).eval A z) b)=
      (fun z=>truth A p.body (Fin.cases (z 0) a) b) by funext z;rw [congrFun e z]] at h
    exact h⟩

theorem predAt (p:APred n r)(t:N n)(a:Fin n→M)(b:Fin r→DSet A P Q):
    truth A (p.at t) a b↔(predValue A p a b).val (eval A t a):=
  truthInstNum A p.body t a b

theorem predNum (p:APred n r)(a:Fin n→M)(b:Fin r→DSet A P Q)(v:M):
    predValue A p.num (Fin.cases v a) b=predValue A p a b:=by
  apply Subtype.ext
  funext w
  apply propext
  change truth A (p.body.run (up shift) id) (Fin.cases w (Fin.cases v a)) b↔_
  rw [truthRun,evalPush]
  rfl
theorem predReal (p:APred n r)(a:Fin n→M)(b:Fin r→DSet A P Q)(S:DSet A P Q):
    predValue A p.real a (Fin.cases S b)=predValue A p a b:=by
  apply Subtype.ext;funext v;apply propext
  exact truthWeakSet A p.body (Fin.cases v a) b S
theorem predVar (X:Fin r)(a:Fin n→M)(b:Fin r→DSet A P Q):predValue A (APred.var X) a b=b X:=by
  apply Subtype.ext; rfl

theorem truthPredSub (p:F n r)(h:APred.Sub n r s)(a:Fin n→M)(b:Fin s→DSet A P Q):
    truth A (p.predSub h) a b↔truth A p a (fun i=>predValue A (h i) a b):=by
  induction p generalizing s with
  | bot | eq=>rfl
  | same X Y=>
    change (∀ v,((predValue A (h X) a b).val v→(predValue A (h Y) a b).val v) ∧
      ((predValue A (h Y) a b).val v→(predValue A (h X) a b).val v))↔_
    constructor
    · intro h';apply Subtype.ext;funext v;exact propext ⟨(h' v).1,(h' v).2⟩
    · intro e v;change predValue A (h X) a b=predValue A (h Y) a b at e;rw [e];exact ⟨id,id⟩
  | bit t X=>exact predAt A (h X) t a b
  | neg p ih=>simp only [F.predSub,truth,ih]
  | imp p q ih jh | and p q ih jh | or p q ih jh=>simp only [F.predSub,truth,ih,jh]
  | allN p ih | exN p ih=>simp only [F.predSub,truth,ih,APred.Sub.num,predNum]
  | allR p ih | exR p ih=>
    simp only [F.predSub,truth,ih]
    have e (S:DSet A P Q):(fun i=>predValue A (h.real i) a (Fin.cases S b))=Fin.cases S (fun i=>predValue A (h i) a b):=by
      funext i;cases i using Fin.cases with
      | zero=>exact predVar A 0 a (Fin.cases S b)
      | succ i=>exact predReal A (h i) a b S
    simp only [e]

theorem truthPredInst (p:F n (r+1))(h:APred n r)(a:Fin n→M)(b:Fin r→DSet A P Q):
    truth A (p.predInstance h) a b↔truth A p a (Fin.cases (predValue A h a b) b):=by
  rw [F.predInstance,truthPredSub]
  have e:(fun i=>predValue A (APred.Sub.put h i) a b)=Fin.cases (predValue A h a b) b:=by
    funext i;cases i using Fin.cases with
    | zero=>rfl
    | succ i=>exact predVar A i a b
  rw [e]

#print axioms flatDef
#print axioms truthPredInst
end Subclock.Deduction.Model
