import OriginalSeedRecoder.Transport.ZeroNormal

/-! Numeric constructors. Quoted types *are* expression trees, so
opening a frozen one uses exactly the same PR term as on a live type.
Age/colour data are attached to the tag, not interpreted as variables. -/
namespace Aperture.PRA.Finite.Expr
open Bridge Code
open Exec (eqv eqvHit eqvMiss eqvE eqvLit litInjective)
variable {M : Type} [Ops M] [Model M]

def mulCode : PR 2 := .recN .zero (add (.proj 0) (.proj 2))
def prodN (x y : M) := at2 mulCode y x

theorem prodZero (x : M) : prodN x Z = Z := by
  unfold prodN at2 mulCode;rw [Equations.recZ,Equations.zero]
theorem prodSucc (x y : M) : prodN x (S y) = prodN x y ⊕ₚ x := by
  unfold prodN at2 mulCode;rw [Equations.recS,addE,Equations.proj,Equations.proj];rfl

def machine : Printer :=
  let u := (.proj 0 : PR 1)
  let t := leftP (leftP u)
  let x := leftP (rightP u)
  let y := rightP (rightP u)
  ⟨eqIf t (constant 6) (inc (add x y))
    (eqIf t (constant 7) (inc (two mulCode y x))
      (eqIf t (constant 8) (inc (inc x))
        (eqIf t (constant 9) (inc (eqIf x y (constant 1) .zero)) .zero)))⟩

theorem evalMachine (n : Nat) (z x y : M) :
    machine.evalLit (pairN (lit n) z) x y =
      if n = 6 then S (x ⊕ₚ y) else if n = 7 then S (prodN x y)
      else if n = 8 then S (S x) else if n = 9 then S (eqv x y O Z) else Z := by
  simp only [Printer.evalLit,machine,at1,pra_eval,push,Fin.cases_zero,eqvE,eqvLit];rfl

theorem plain {n : Nat} (h : n < 6) (z x y : M) :
    machine.smart (pairN (lit n) z) x y = tree (pairN (lit n) z) x y := by
  simp only [Printer.smart,evalMachine,ite_eq_right (show n ≠ 6 by omega),
    ite_eq_right (show n ≠ 7 by omega),ite_eq_right (show n ≠ 8 by omega),ite_eq_right (show n ≠ 9 by omega),
    condZ]
  by_cases a : x = number (data x)
  · rw [eqvHit _ _ a]
    by_cases b : y = number (data y)
    · rw [eqvHit _ _ b]
    · rw [eqvMiss _ _ b]
  · rw [eqvMiss _ _ a]

def tagAt (n : Nat) (z : M) := pairN (lit n) z
def rigid (a : M) := tree (tagAt 3 Z) a Z
def tagged (c i a : M) := tree (tagAt 4 (pairN c i)) a Z
def arrow (x y : M) := tree (tagAt 1 Z) x y
def uni (x : M) := tree (tagAt 1 O) x Z
def name (x : M) := tree (tagAt 1 (lit 2)) x Z
def args (n t : M) := tree (tagAt 5 Z) n t
def token : M := rigid (number O)
def bot : M := rigid (number Z)
def opened (x a : M) := machine.plug x Z a
def wk (x : M) := machine.weaken x
def read (x t : M) := x = args (name (lo (lo x))) (hi x) ∧ t = opened (lo (lo x)) (hi x)

theorem readArgs (x a t : M) : read (args (name x) a) t ↔ t = opened x a := by
  simp only [read,args,name,loTree,hiTree,true_and]

theorem tagGreater {n : Nat} (h : 0 < n) (a : M) : F (tagAt n a) ≠ Z := by
  rw [tagAt,fstPair]
  exact fun e => (Nat.ne_of_gt h) (litInjective n 0 e)

theorem advanceAt {n : Nat} (h : n ≠ 1) (a i : M) : advance (tagAt n a) i = i := by
  rw [advance,tagAt,fstPair,eqvMiss]
  exact fun e => h (litInjective n 1 e)

theorem advanceBind (a i : M) : advance (tagAt 1 a) i = S i := by
  rw [advance,tagAt,fstPair,eqvHit _ _ (show (lit 1 : M) = O from rfl)]

theorem plugAt {n : Nat} (h : 1 < n) (q : n < 6) (z x y i a : M) :
    machine.plug (tree (tagAt n z) x y) i a =
      tree (tagAt n z) (machine.plug x i a) (machine.plug y i a) := by
  rw [Printer.plugNode _ (tagGreater (n:=n) (by omega) z),
    advanceAt (n:=n) (by omega),tagAt,plain q]

theorem plugBind (z x y i a : M) :
    machine.plug (tree (tagAt 1 z) x y) i a =
      tree (tagAt 1 z) (machine.plug x (S i) a) (machine.plug y (S i) a) := by
  rw [Printer.plugNode _ (tagGreater (n:=1) (by decide) z),
    advanceBind,tagAt,plain (n:=1) (by decide)]

theorem shiftAt {n : Nat} (h : 1 < n) (q : n < 6) (z x y i a : M) :
    machine.shift (tree (tagAt n z) x y) i a =
      tree (tagAt n z) (machine.shift x i a) (machine.shift y i a) := by
  rw [Printer.shiftNode _ (tagGreater (n:=n) (by omega) z),
    advanceAt (n:=n) (by omega),tagAt,plain q]

theorem shiftBind (z x y i a : M) :
    machine.shift (tree (tagAt 1 z) x y) i a =
      tree (tagAt 1 z) (machine.shift x (S i) a) (machine.shift y (S i) a) := by
  rw [Printer.shiftNode _ (tagGreater (n:=1) (by decide) z),
    advanceBind,tagAt,plain (n:=1) (by decide)]

theorem plugRigid (x i a : M) :
    machine.plug (rigid x) i a = rigid (machine.plug x i a) := by
  rw [rigid,plugAt (n:=3) (by decide) (by decide),Printer.plugZ,rigid]

theorem plugTagged (c j x i a : M) :
    machine.plug (tagged c j x) i a = tagged c j (machine.plug x i a) := by
  rw [tagged,plugAt (n:=4) (by decide) (by decide),Printer.plugZ,tagged]

theorem plugArrow (x y i a : M) :
    machine.plug (arrow x y) i a = arrow (machine.plug x (S i) a) (machine.plug y (S i) a) := by
  rw [arrow,plugBind,arrow]

theorem plugUni (x i a : M) :
    machine.plug (uni x) i a = uni (machine.plug x (S i) a) := by
  rw [uni,plugBind,Printer.plugZ,uni]

theorem plugName (x i a : M) :
    machine.plug (name x) i a = name (machine.plug x (S i) a) := by
  rw [name,plugBind,Printer.plugZ,name]

theorem plugArgs (x y i a : M) :
    machine.plug (args x y) i a = args (machine.plug x i a) (machine.plug y i a) := by
  rw [args,plugAt (n:=5) (by decide) (by decide),args]

theorem shiftRigid (x i a : M) :
    machine.shift (rigid x) i a = rigid (machine.shift x i a) := by
  rw [rigid,shiftAt (n:=3) (by decide) (by decide),Printer.shiftZ,rigid]

theorem shiftTagged (c j x i a : M) :
    machine.shift (tagged c j x) i a = tagged c j (machine.shift x i a) := by
  rw [tagged,shiftAt (n:=4) (by decide) (by decide),Printer.shiftZ,tagged]

theorem shiftArrow (x y i a : M) :
    machine.shift (arrow x y) i a = arrow (machine.shift x (S i) a) (machine.shift y (S i) a) := by
  rw [arrow,shiftBind,arrow]

theorem shiftUni (x i a : M) :
    machine.shift (uni x) i a = uni (machine.shift x (S i) a) := by
  rw [uni,shiftBind,Printer.shiftZ,uni]

theorem shiftName (x i a : M) :
    machine.shift (name x) i a = name (machine.shift x (S i) a) := by
  rw [name,shiftBind,Printer.shiftZ,name]

theorem shiftArgs (x y i a : M) :
    machine.shift (args x y) i a = args (machine.shift x i a) (machine.shift y i a) := by
  rw [args,shiftAt (n:=5) (by decide) (by decide),args]

theorem plugToken (i a : M) : machine.plug token i a = token := by
  rw [token,plugRigid,Printer.plugNum]
theorem plugBot (i a : M) : machine.plug bot i a = bot := by
  rw [bot,plugRigid,Printer.plugNum]
theorem plugOpened (x b i a : M) :
    machine.plug (opened x b) i a = opened (machine.plug x (S i) a) (machine.plug b i a) :=
  machine.openExchange x i a b
theorem plugWk (x i a : M) :
    machine.plug (wk x) (S i) a = wk (machine.plug x i a) := machine.weakenOpen ..
theorem openedWk (x a : M) (h : machine.normal x) : opened (wk x) a = x :=
  machine.cancelOpen _ _ h
theorem readPlug {x t : M} (h : read x t) (i a : M) :
    read (machine.plug x i a) (machine.plug t i a) := by
  rw [h.2,plugOpened]
  conv => lhs; rw [h.1]
  rw [plugArgs,plugName,readArgs]

#print axioms readPlug
end Aperture.PRA.Finite.Expr
