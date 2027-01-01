import PRALogic.ModelAutomation.PackedArithmetic

/-! Fixed finite windows of arbitrary external width. A window is stored
newest-first as a nested original PR Cantor pair, with a literal zero
sentinel. Its length is a type index of the generated program; no dynamic
array or unverified history access is introduced. -/
set_option autoImplicit false
namespace Aperture.PRA.FiniteWindow
open Aperture.Bridge Aperture.Code Aperture.PRA.Packed

def pack {n:Nat} : (w:Nat)→(Fin w→PR n)→PR n
  | 0,_=>.zero
  | w+1,v=>pair (v 0) (pack w (fun i=>v i.succ))

def select {n:Nat}(p:PR n): {w:Nat}→Fin w→PR n
  | 0,i=>i.elim0
  | _w+1,i=>Fin.cases (one first p) (fun j=>select (one second p) j) i

variable {M:Type}[Ops M]

def packed : (w:Nat)→(Fin w→M)→M
  | 0,_=>Z
  | w+1,v=>pairN (v 0) (packed w (fun i=>v i.succ))

def get (p:M):{w:Nat}→Fin w→M
  | 0,i=>i.elim0
  | _w+1,i=>Fin.cases (F p) (fun j=>get (G p) j) i

variable [Model M]

theorem packE {n:Nat}(w:Nat)(p:Fin w→PR n)(v:Fin n→M):
    eval (pack w p) v=packed w (fun i=>eval (p i) v):=by
  induction w with
  | zero=>exact Equations.zero _
  | succ w ih=>rw [pack,packed,pairE,ih]

theorem selectE {n w:Nat}(p:PR n)(i:Fin w)(v:Fin n→M):
    eval (select p i) v=get (eval p v) i:=by
  induction w generalizing p with
  | zero=>exact i.elim0
  | succ w ih=>
    refine Fin.cases ?_ (fun j=>?_ ) i
    · rw [select,get,Fin.cases_zero,Fin.cases_zero,oneE,fE]
    · rw [select,get,Fin.cases_succ,Fin.cases_succ,ih,oneE,gE]

theorem getPacked (w:Nat)(v:Fin w→M)(i:Fin w):
    get (packed w v) i=v i:=by
  induction w with
  | zero=>exact i.elim0
  | succ w ih=>
    refine Fin.cases ?_ (fun j=>?_ ) i
    · rw [packed,get,Fin.cases_zero,fstPair]
    · rw [packed,get,Fin.cases_succ,sndPair,ih]

/-- The step receives the previous window newest-first, then its
predecessor index and captured parameter values. -/
def args {α:Type}{w k:Nat}(values:Fin w→α)(i:α)(v:Fin k→α):Fin (w+(k+1))→α :=
  Fin.addCases values (push i v)

def step {w k:Nat}(s:PR ((w+1)+(k+1))):PR (k+2):=
  let p:PR (k+2):=.proj 0
  let value:=.comp s (Fin.addCases (fun i=>select p i) (fun j=>.proj j.succ))
  pack (w+1) (push value (fun j=>select p j.castSucc))

def history {w k:Nat}(b:Fin (w+1)→PR k)(s:PR ((w+1)+(k+1))):PR (k+1):=
  .recN (pack (w+1) b) (step s)

def output {w k:Nat}(b:Fin (w+1)→PR k)(s:PR ((w+1)+(k+1))):PR (k+1):=
  select (history b s) (Fin.last w)

def values {w k:Nat}(b:Fin (w+1)→PR k)(s:PR ((w+1)+(k+1)))(i:M)(v:Fin k→M):
    Fin (w+1)→M:=fun j=>get (eval (history b s) (push i v)) j

theorem historyZero {w k:Nat}(b:Fin (w+1)→PR k)(s:PR ((w+1)+(k+1)))(v:Fin k→M):
    eval (history b s) (push Z v)=packed (w+1) (fun j=>eval (b j) v):=by
  rw [history,Equations.recZ,packE]

theorem historySucc {w k:Nat}(b:Fin (w+1)→PR k)(s:PR ((w+1)+(k+1)))(i:M)(v:Fin k→M):
    eval (history b s) (push (S i) v)=
      packed (w+1) (push (eval s (args (values b s i v) i v)) (fun j=>values b s i v j.castSucc)):=by
  unfold history step
  rw [Equations.recS,packE]
  congr 1
  funext j
  refine Fin.cases ?_ (fun z=>?_) j
  · simp only [push,Fin.cases_zero,Equations.comp]
    congr 1
    funext q
    refine Fin.addCases ?_ ?_ q
    · intro u
      rw [Fin.addCases_left,selectE,Equations.proj]
      unfold args values history
      rw [Fin.addCases_left];rfl
    · intro u
      rw [Fin.addCases_right,Equations.proj]
      unfold args
      rw [Fin.addCases_right];rfl
  · simp only [push,Fin.cases_succ,selectE,Equations.proj]
    rfl

theorem valuesZero {w k:Nat}(b:Fin (w+1)→PR k)(s:PR ((w+1)+(k+1)))(v:Fin k→M):
    values b s Z v=fun j=>eval (b j) v:=by
  funext j
  unfold values
  rw [historyZero,getPacked]

theorem valuesSucc {w k:Nat}(b:Fin (w+1)→PR k)(s:PR ((w+1)+(k+1)))(i:M)(v:Fin k→M):
    values b s (S i) v=push (eval s (args (values b s i v) i v)) (fun j=>values b s i v j.castSucc):=by
  funext j
  unfold values
  rw [historySucc,getPacked]
  rfl

theorem outputRead {w k:Nat}(b:Fin (w+1)→PR k)(s:PR ((w+1)+(k+1)))(i:M)(v:Fin k→M):
    eval (output b s) (push i v)=values b s i v (Fin.last w):=by
  unfold output values
  rw [selectE]

/-- External finite successor iteration over an arbitrary PRA model. -/
def advance (i:M):Nat→M
  | 0=>i
  | n+1=>S (advance i n)

omit [Model M] in
theorem advanceSucc (i:M)(d:Nat):advance (S i) d=S (advance i d):=by
  induction d with
  | zero=>rfl
  | succ d ih=>change S (advance (S i) d)=S (S (advance i d));rw [ih]

/-- A value already present in the finite state appears one position
older after each transition, until it leaves the window. This is
induction on the external finite width, not an extra model axiom. -/
theorem shiftRead {w k:Nat}(b:Fin (w+1)→PR k)(s:PR ((w+1)+(k+1)))(i:M)(v:Fin k→M)
    (j:Fin (w+1))(d:Nat)(h:j.val+d<w+1):
    values b s (advance i d) v ⟨j.val+d,h⟩=values b s i v j:=by
  induction d with
  | zero=>
    have e:(⟨j.val+0,h⟩:Fin (w+1))=j:=Fin.ext (by simp)
    rw [advance,e]
  | succ d ih=>
    have hd:j.val+d<w:=by omega
    let z:Fin w:=⟨j.val+d,hd⟩
    have e:(⟨j.val+(d+1),h⟩:Fin (w+1))=z.succ:=Fin.ext (by rfl)
    rw [advance,e,valuesSucc]
    change values b s (advance i d) v z.castSucc=_
    exact ih (by omega)

theorem outputAt {w k:Nat}(b:Fin (w+1)→PR k)(s:PR ((w+1)+(k+1)))(i:M)(v:Fin k→M)(j:Fin (w+1)):
    eval (output b s) (push (advance i (w-j.val)) v)=values b s i v j:=by
  rw [outputRead]
  have h:j.val+(w-j.val)=w:=by have t:=j.isLt;omega
  have e:(⟨j.val+(w-j.val),by rw [h];omega⟩:Fin (w+1))=Fin.last w:=Fin.ext h
  rw [←e]
  exact shiftRead b s i v j (w-j.val) (by rw [h];omega)

theorem outputInitial {w k:Nat}(b:Fin (w+1)→PR k)(s:PR ((w+1)+(k+1)))(v:Fin k→M)(j:Fin (w+1)):
    eval (output b s) (push (advance Z (w-j.val)) v)=eval (b j) v:=by
  rw [outputAt,valuesZero]

/-- Literal PR output recurrence at every fixed nonempty width,
in every PRA model. The order of predecessor values is newest-first. -/
theorem outputWindowStep {w k:Nat}(b:Fin (w+1)→PR k)(s:PR ((w+1)+(k+1)))(i:M)(v:Fin k→M):
    eval (output b s) (push (advance i (w+1)) v)=
      eval s (args (fun j=>eval (output b s) (push (advance i (w-j.val)) v)) i v):=by
  have eq:advance i (w+1)=advance (S i) (w-(0:Fin (w+1)).val):=by
    change S (advance i w)=advance (S i) w
    exact (advanceSucc i w).symm
  rw [eq,outputAt,valuesSucc]
  change eval s (args (values b s i v) i v)=_
  congr 2
  funext j
  exact (outputAt b s i v j).symm

#print axioms outputWindowStep
#print axioms valuesZero
#print axioms valuesSucc
#print axioms outputRead
end Aperture.PRA.FiniteWindow
