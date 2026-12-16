import GentzenSocketFresh

/-! A nonescaping witness for every set sort and a shared predicate on two distinct reals. -/
namespace Gentzen.Reducer
open Z3Source
set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 1200000
set_option pp.proofs false

namespace Examples
open Gentzen.Socket.Spine

def same (s : SortTy) := Fm.eq (.set s) (.setVar s 0) (.setVar s 0)
def goal (s : SortTy) := Fm.ex (.set s) (same s)

def stock (s : SortTy) : Pf :=
  .letSet s .bot ⟨[],[goal s]⟩
    (.wkL (specFormula s .bot)
      (.exR (.set s) (same s) (.setVar s 0) (.eqRefl (.set s) (.setVar s 0))))

def inhabited {c : Ctx} {s : SortTy} (ws : c.allows (.set s) = true) :
    Done c [] [goal s] := by
  have sameW (d : Ctx) (h : d.allows (.set s) = true) :
      (same s).wf (d.push (.set s)) = true := by
    have v : (Tm.setVar s 0).has (d.push (.set s)) (.set s) = true := OpenWf.vn h
    simp [same,Fm.wf,v,Ctx.allows_push,h]
  have w : Scoped c [goal s] := by simp [Scoped,goal,Fm.wf,sameW c ws,ws]
  have v : (Tm.setVar s 0).has (c.push (.set s)) (.set s) = true := OpenWf.vn ws
  have u : (c.push (.set s)).allows (.set s) = true := by simp [Ctx.allows_push,ws]
  have a : Done (c.push (.set s)) [] [(same s).subst (.set s) 0 (.setVar s 0)] :=
    ⟨.eqRefl (.set s) (.setVar s 0),by simp [infer,u,v,same,Fm.subst,Tm.subst],by trivial⟩
  have b := a.exR u (sameW _ u) v
  have j : (goal s).lift (.set s) 0 = goal s := by
    simp [goal,same,Fm.lift,Tm.lift,under]
  apply Done.name (a:=.bot) ws rfl rfl w
  simp only [List.map_nil,List.map_cons,j]
  exact b.wkL (OpenWf.specFits ws rfl)

theorem z2 : Relative exampleProof ∧ infer Ctx.z2 exampleProof = some claim :=
  ⟨⟨Or.inr ⟨claim,.nat,.bot,_,rfl,rfl,rfl⟩,by trivial⟩,works.1⟩

def r (i : Nat) := Tm.setVar .nat i
def cls := Tm.setVar .real 0
def always := Fm.eq .real (r 0) (r 0)
def S := specFormula .real always
def ask (i : Nat) := Fm.mem .real (r i) cls
def pair := Fm.and (ask 1) (ask 0)
def existsC := Fm.ex .cls pair
def stmt := Fm.all .real (.all .real existsC)
def Γ := (Ctx.z3.push .real).push .real
def caller := Γ.push .cls

/-- The same code schema, selecting a distinct actual set slot each time. -/
def invoke (i : Nat) : Pf :=
  let a := Fm.eq .real (r i) (r i)
  .allL .real (.iff (ask 0) always) (r i)
    (.andL2 (.imp (ask i) a)
      (.impL (.unfocusR 1 (.wkR (ask i) (.eqRefl .real (r i)))) (.id (ask i))))

def join : Pf :=
  .exR .cls pair cls (.andR (invoke 1) (invoke 0))

def closed : Pf :=
  .allR .real (.all .real existsC) ⟨[],[]⟩
    (.allR .real existsC ⟨[],[]⟩
      (.letSet .real always ⟨[],[existsC]⟩ join))

theorem left : infer caller (invoke 1) = some ⟨[S],[ask 1]⟩ := by decide
theorem right : infer caller (invoke 0) = some ⟨[S],[ask 0]⟩ := by decide

theorem z3 : infer Ctx.z3 closed = some ⟨[],[stmt]⟩ ∧
    Relative closed ∧ cuts closed = 1 ∧ ask 1 ≠ ask 0 := by
  refine ⟨by decide,?_,by decide,by decide⟩
  exact ⟨Or.inr ⟨⟨[],[existsC]⟩,.real,always,join,rfl,rfl,rfl⟩,
    ⟨by trivial,by trivial⟩,⟨by trivial,by trivial⟩⟩
end Examples

end Gentzen.Reducer

#print axioms Gentzen.Reducer.Examples.inhabited
#print axioms Gentzen.Reducer.Examples.z2
#print axioms Gentzen.Reducer.Examples.left
#print axioms Gentzen.Reducer.Examples.right
#print axioms Gentzen.Reducer.Examples.z3
