import OrderTypeConfluence
import OrderGradedTyping
import OrderTypeDenotation

set_option autoImplicit false
set_option warningAsError true
namespace NativeLongAsk.EquationalOrders
open NativeLongAsk TypeConfluence

/-- Regard the existing untyped beta algebra with two inert constructors
as a formal order-expression language, rather than as a typed program.
Type abstraction and specialization are erased, not executed. -/
def erase : Term → Ty
  | .var i => .var i
  | .lam _ b => .lam .star (erase b)
  | .app f a => .app (erase f) (erase a)
  | .gen _ b => erase b
  | .spec f _ => erase f
  | .ask f => .arr (.all .star (.var 0)) (erase f) -- unused on the pure fragment

theorem eraseRen (t:Term) (r:Nat→Nat):
    erase (t.ren r) = (erase t).ren r := by
  induction t generalizing r <;> simp [erase,Term.ren,Ty.ren,upRen, *]

theorem eraseTyRen (t:Term) (r:Nat→Nat):
    erase (t.tyRen r)=erase t := by
  induction t generalizing r <;> simp [erase,Term.tyRen, *]

theorem eraseTySub (t:Term) (s:Nat→Ty):
    erase (t.tySub s)=erase t := by
  induction t generalizing s <;> simp [erase,Term.tySub, *]

theorem eraseSub (t:Term) (s:Nat→Term):
    erase (t.sub s)=(erase t).sub (erase ∘ s):=by
  induction t generalizing s with
  | var=>rfl
  | lam a b ih =>
    simp only [Term.sub,erase,Ty.sub,ih]
    congr
    funext i
    cases i with
    | zero=>rfl
    | succ i=>exact eraseRen _ _
  | app f a ih jh=>simp [Term.sub,erase,Ty.sub,ih,jh]
  | gen k b ih =>
    simp only [Term.sub,erase,ih]
    congr 1
    funext i
    exact eraseTyRen _ _
  | spec f a ih=>exact ih s
  | ask f ih=>simp [Term.sub,erase,Ty.sub,Ty.upSub,ih]

theorem erasePlug (b a:Term):erase (b.plug a)=(erase b).plug (erase a):=by
  rw [Term.plug,eraseSub,Ty.plug]
  congr 1
  funext i;cases i <;> rfl

theorem eqAppL {a b:Ty}(h:TyEq a b)(x:Ty):TyEq (.app a x) (.app b x):=by
  induction h with
  | refl=>exact .refl _
  | edge h=>exact .edge (.appL h)
  | symm _ ih=>exact .symm ih
  | trans _ _ ih jh=>exact .trans ih jh

theorem eqAppR {a b:Ty}(h:TyEq a b)(x:Ty):TyEq (.app x a) (.app x b):=by
  induction h with
  | refl=>exact .refl _
  | edge h=>exact .edge (.appR h)
  | symm _ ih=>exact .symm ih
  | trans _ _ ih jh=>exact .trans ih jh

theorem eqArrL {a b:Ty}(h:TyEq a b)(x:Ty):TyEq (.arr a x) (.arr b x):=by
  induction h with
  | refl=>exact .refl _
  | edge h=>exact .edge (.arrL h)
  | symm _ ih=>exact .symm ih
  | trans _ _ ih jh=>exact .trans ih jh

theorem eqArrR {a b:Ty}(h:TyEq a b)(x:Ty):TyEq (.arr x a) (.arr x b):=by
  induction h with
  | refl=>exact .refl _
  | edge h=>exact .edge (.arrR h)
  | symm _ ih=>exact .symm ih
  | trans _ _ ih jh=>exact .trans ih jh

theorem manyEq {a b:Ty}(h:Multi Par a b):TyEq a b:=by
  have aux {x y : Ty} (p : Multi TyStep x y) : TyEq x y := by
    induction p with
    | refl=>exact .refl _
    | next h _ ih=>exact .trans (.edge h) ih
  exact aux h.sequential

theorem arrMulti {t u:Ty}(h:Multi Par t u){a b:Ty}(ht:t=.arr a b):
    ∃ c d,u=.arr c d∧Multi Par a c∧Multi Par b d:=by
  induction h generalizing a b with
  | refl x=>exact ⟨a,b,ht,.refl _,.refl _⟩
  | next h _ ih=>
    subst_vars
    cases h with
    | arr h k=>
      obtain ⟨c,d,e,p,q⟩:=ih rfl
      exact ⟨c,d,e,.next h p,.next k q⟩

theorem eqArrIff (a b c d:Ty):TyEq (.arr a b) (.arr c d)↔TyEq a c∧TyEq b d:=by
  constructor
  · intro h
    obtain ⟨z,p,q⟩:=tyEqCommon h
    obtain ⟨x,y,hz,px,py⟩:=arrMulti p rfl
    obtain ⟨u,v,hz',qu,qv⟩:=arrMulti q rfl
    rw [hz] at hz'
    cases hz'
    exact ⟨.trans (manyEq px) (.symm (manyEq qu)),.trans (manyEq py) (.symm (manyEq qv))⟩
  · intro h
    exact .trans (eqArrL h.1 b) (eqArrR h.2 c)

/-- Closed, inert tags: distinct labels cannot become equal under beta. -/
def tag (n:Nat):Ty:=.all (levelKind n) (.var 0)

theorem tagPar (n:Nat){t:Ty}(h:Par (tag n) t):t=tag n:=by
  cases h with | all h=>cases h; rfl

theorem tagMulti (n:Nat){t:Ty}(h:Multi Par (tag n) t):t=tag n:=by
  have gen {a b:Ty}(h:Multi Par a b)(ha:a=tag n):b=tag n:=by
    induction h with
    | refl=>exact ha
    | next h _ ih=>
      subst_vars
      exact ih (tagPar n h)
  exact gen h rfl

theorem levelInjective {n m:Nat}(h:levelKind n=levelKind m):n=m:=by
  induction n generalizing m with
  | zero=>cases m <;> simp_all [levelKind]
  | succ n ih=>cases m with
    | zero=>simp [levelKind] at h
    | succ m=>exact congrArg Nat.succ (ih (Kind.arr.inj h).1)

theorem tagEqIff (n m:Nat):TyEq (tag n) (tag m)↔n=m:=by
  constructor
  · intro h
    obtain ⟨z,p,q⟩:=tyEqCommon h
    have e:tag n=tag m:=(tagMulti n p).symm.trans (tagMulti m q)
    exact levelInjective (Ty.all.inj e).1
  · rintro rfl;exact .refl _

#print axioms eraseSub
#print axioms erasePlug
#print axioms eqArrIff
#print axioms tagEqIff
end NativeLongAsk.EquationalOrders
