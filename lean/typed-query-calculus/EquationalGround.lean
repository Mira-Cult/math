import EquationalCandidates
set_option autoImplicit false
set_option warningAsError true
namespace NativeLongAsk.EquationalOrders
open NativeLongAsk TypeDenotation OrderFormation OrderPotential OrderGradedTyping

def zero : Ty:=tag 0
def one : Ty:=tag 1
def plus (a b:Ty):Ty:=.arr (tag 2) (.arr a b)
def product (a b:Ty):Ty:=.arr (tag 3) (.arr a b)
def power (a:Ty):Ty:=.arr (tag 4) a
def indexedSum (f:Ty):Ty:=.arr (tag 5) f
def param (n:Nat):Ty:=tag (6+n)
def num (n:Nat):Ty:=erase (numeral n)

/-- Ground order expressions admitted by one positive equational
closure. Only the syntax of order operations and beta equality enter. -/
inductive Generated : Ty→Prop where
  | zero : Generated zero
  | one : Generated one
  | param (i:Nat):Generated (param i)
  | plus {a b}:Generated a→Generated b→Generated (plus a b)
  | product {a b}:Generated a→Generated b→Generated (product a b)
  | power {a}:Generated a→Generated (power a)
  | indexed {f}:(∀ n,Generated (.app f (num n)))→Generated (indexedSum f)
  | eq {a b}:TyEq a b→Generated a→Generated b

def ground : Candidate := ⟨Generated,fun e h=>.eq e h⟩

def natCandidate : Candidate:=universal .star (fun X=>arrow (arrow X X) (arrow X X))

theorem natDenote (e:Env):Denote algebra e CN ⟨.star,natCandidate⟩:=by
  apply Denote.all
  intro X
  have x:Denote algebra (⟨.star,X⟩::e) (.var 0) ⟨.star,X⟩:=.var rfl
  exact .arr (.arr x x) (.arr x x)

def iterate (f x:Ty):Nat→Ty
  | 0=>x
  | n+1=>.app f (iterate f x n)

theorem iterSub (n:Nat)(f x:Ty)(σ:Nat→Ty):
    (erase (iterateBody n)).sub (consSub x (consSub f σ))=iterate f x n:=by
  induction n with
  | zero=>rfl
  | succ n ih=>exact congrArg (Ty.app f) ih

theorem numeralEq (n:Nat)(f x:Ty):TyEq (.app (.app (num n) f) x) (iterate f x n):=by
  let b:=erase (iterateBody n)
  have eq:TyEq (.app (num n) f) (.lam .star (b.sub (Ty.upSub (consSub f Ty.var)))):=by
    exact .edge (.beta _ _ _)
  apply TyEq.trans (eqAppL eq x)
  apply TyEq.trans (.edge (.beta _ _ _))
  rw [betaSub,iterSub]
  exact .refl _

theorem numeralCandidate (n:Nat):natCandidate.holds (num n):=by
  intro X f hf x hx
  have h:∀ i, X.holds (iterate f x i):=by
    intro i;induction i with
    | zero=>exact hx
    | succ i ih=>exact hf _ ih
  exact X.saturated (.symm (numeralEq n f x)) (h n)

def binaryPrim (i:Nat):Ty:=.lam .star (.lam .star (.arr (tag i) (.arr (.var 1) (.var 0))))
def unaryPrim (i:Nat):Ty:=.lam .star (.arr (tag i) (.var 0))

theorem binaryEq (i:Nat)(a b:Ty):
    TyEq (.app (.app (binaryPrim i) a) b) (.arr (tag i) (.arr a b)):=by
  have eq:TyEq (.app (binaryPrim i) a) (.lam .star (.arr (tag i) (.arr (a.ren (·+1)) (.var 0)))):=by
    exact .edge (.beta _ _ _)
  apply TyEq.trans (eqAppL eq b)
  apply TyEq.trans (.edge (.beta _ _ _))
  change TyEq (.arr (tag i) (.arr ((a.ren (·+1)).plug b) b)) _
  rw [Ty.plug_lift]
  exact .refl _

theorem unaryEq (i:Nat)(a:Ty):TyEq (.app (unaryPrim i) a) (.arr (tag i) a):=
  .edge (.beta _ _ _)

theorem binPlus : (arrow ground (arrow ground ground)).holds (binaryPrim 2):=by
  intro a ha b hb
  exact .eq (.symm (binaryEq 2 a b)) (.plus ha hb)

theorem binProduct : (arrow ground (arrow ground ground)).holds (binaryPrim 3):=by
  intro a ha b hb
  exact .eq (.symm (binaryEq 3 a b)) (.product ha hb)

theorem unaryPower : (arrow ground ground).holds (unaryPrim 4):=by
  intro a ha
  exact .eq (.symm (unaryEq 4 a)) (.power ha)

theorem unaryIndexed : (arrow (arrow natCandidate ground) ground).holds (unaryPrim 5):=by
  intro f hf
  exact .eq (.symm (unaryEq 5 f)) (.indexed (fun n=>hf _ (numeralCandidate n)))

def I : Ty:=.var 0
/-- The actual six pure order operators' common signature. -/
def primitiveContext : List Ty := [I,I,.arr I (.arr I I),.arr I (.arr I I),.arr I I,.arr (.arr CN I) I]

def primitive : Nat→Ty
  | 0=>zero
  | 1=>one
  | 2=>binaryPrim 2
  | 3=>binaryPrim 3
  | 4=>unaryPrim 4
  | 5=>unaryPrim 5
  | _=>zero

def rootEnv : Env:=[⟨.star,ground⟩]

theorem baseDenote : Denote algebra rootEnv I ⟨.star,ground⟩:=.var rfl

theorem primitiveRealizes : Realizes rootEnv primitiveContext primitive:=by
  intro i A h
  rcases i with _|i
  · simp [primitiveContext] at h;subst A;exact ⟨ground,baseDenote,.zero⟩
  rcases i with _|i
  · simp [primitiveContext] at h;subst A;exact ⟨ground,baseDenote,.one⟩
  rcases i with _|i
  · simp [primitiveContext] at h;subst A;exact ⟨_,.arr baseDenote (.arr baseDenote baseDenote),binPlus⟩
  rcases i with _|i
  · simp [primitiveContext] at h;subst A;exact ⟨_,.arr baseDenote (.arr baseDenote baseDenote),binProduct⟩
  rcases i with _|i
  · simp [primitiveContext] at h;subst A;exact ⟨_,.arr baseDenote baseDenote,unaryPower⟩
  rcases i with _|i
  · simp [primitiveContext] at h;subst A;exact ⟨_,.arr (.arr (natDenote _) baseDenote) baseDenote,unaryIndexed⟩
  · simp [primitiveContext] at h

/-- No reader translation is used: every actual grade-typed pure
ground operator expression belongs to the independent equational closure. -/
theorem pureGenerated {g:Nat}{t:Term}(h:GTyped g [.star] primitiveContext t I)(hp:Pure t):
    Generated ((erase t).sub primitive):=by
  have hc:ContextOK g [.star]:=by
    intro i k hi
    cases i with
    | zero=>simp at hi;subst k;exact allowedStar _
    | succ i=>simp at hi
  exact fundamental h hp hc rootEnv rfl primitive primitiveRealizes ground baseDenote

#print axioms numeralCandidate
#print axioms unaryIndexed
#print axioms pureGenerated
end NativeLongAsk.EquationalOrders
