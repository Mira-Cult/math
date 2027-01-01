import PRAL2BridgeMathlib436.Trajectory.Append
import L2Logic.RelationOrdinaryInduction

set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.Arithmetized.Trajectory
open L2Logic.L2 L2Logic.ACA0.Context L2Logic.Arithmetized
open L2Logic.Arithmetized.Relation
open L2Logic.CodedOmega.Literal L2Logic.CodedOmega.Literal.ModelArithmetic
open L2Logic.CodedOmega.Literal.L2Transfer
open PALogic.Spec.PA PALogic.PRRepresentation Aperture.Bridge Aperture.Code
variable {T:L2Logic.L2.Form→Prop}{Γ:List L2Logic.L2.Form}

def beforeBound : Relation 3 := .check (ltFlag (.proj 0) (.proj 2))

def firstLookup : PR 3 := .comp lookupLiteral (v2 (.proj 1) (.proj 0))
def nextLookup : PR 3 := .comp lookupLiteral (v2 (.proj 1) (inc (.proj 0)))

def edgeAt (r:Relation 2) : Relation 3 :=
  r.mapPRInputs (v2 firstLookup nextLookup)

def steps (r:Relation 2) : Relation 2 :=
  .all (.imp beforeBound (edgeAt r))

theorem beforeRead (i w n:Term):
    D T Γ (beforeBound.compile (v3 i w n)) ↔ D T Γ (.lt i n) :=
  ltFlagRead (.proj 0) (.proj 2) (v3 i w n) i n (eqRefl _) (eqRefl _)

theorem edgeRead (r:Relation 2)(i w n a b:Term)
    (ha:D T Γ (graph lookupLiteral (v2 w i) a))
    (hb:D T Γ (graph lookupLiteral (v2 w (.succ i)) b)):
    D T Γ ((edgeAt r).compile (v3 i w n)) ↔ D T Γ (r.compile (v2 a b)) := by
  apply mapPRRead
  intro j
  refine Fin.cases ?_ (fun k=>Fin.cases ?_ (fun z=>Fin.elim0 z) k) j
  · exact graphCompIntro lookupLiteral _ (v3 i w n) (v2 w i) a
      (fun k=>Fin.cases (eqRefl _) (fun j=>Fin.cases (eqRefl _) (fun z=>Fin.elim0 z) j) k) ha
  · have si : D T Γ (graph (inc (.proj 0)) (v3 i w n) (.succ i)) :=
      graphCompIntro .succ (fun _=>.proj 0) (v3 i w n) (fun _=>i) _ (fun _=>eqRefl _) (eqRefl _)
    exact graphCompIntro lookupLiteral _ (v3 i w n) (v2 w (.succ i)) b
      (fun k=>Fin.cases (eqRefl _) (fun j=>Fin.cases si (fun z=>Fin.elim0 z) j) k) hb

theorem stepsAt (r:Relation 2)(w n i a b:Term)
    (h:D T Γ ((steps r).compile (v2 w n)))
    (lt:D T Γ (.lt i n))
    (ha:D T Γ (graph lookupLiteral (v2 w i) a))
    (hb:D T Γ (graph lookupLiteral (v2 w (.succ i)) b)):
    D T Γ (r.compile (v2 a b)) :=
  (edgeRead r i w n a b ha hb).mp
    (mp (allCompileElim (.imp beforeBound (edgeAt r)) (v2 w n) i h) ((beforeRead i w n).mpr lt))

theorem stepsZero (r:Relation 2)(w:Term):
    D T Γ ((steps r).compile (v2 w .zero)) := by
  apply allCompileIntroFresh _ _ []
  intro i _ _ _
  apply introImp
  let Δ:=Γ++[beforeBound.compile (v3 (.var i) w .zero)]
  change D T Δ ((edgeAt r).compile (v3 (.var i) w .zero))
  have lt : D T Δ (.lt (.var i) .zero) := (beforeRead (.var i) w .zero).mp (hyp (by simp [Δ]))
  exact mp (mp ((under T Δ).ex_falso _ _) (lift (.ax (.ltZero (.var i))))) lt

theorem stepsAppendOld (r:Relation 2)(w n b v i:Term)
    (h:D T Γ ((steps r).compile (v2 w n)))
    (up:D T Γ (graph witnessPush (v3 (.succ n) b w) v))
    (lt:D T Γ (.lt i n)):
    D T Γ ((edgeAt r).compile (v3 i v (.succ n))) := by
  let goal := (edgeAt r).compile (v3 i v (.succ n))
  apply withGraphValue lookupLiteral (v2 w i) goal []
  intro x _ hx
  let Δ:=Γ++[graph lookupLiteral (v2 w i) (.var x)]
  have E:∀ f∈Γ,f∈Δ:=fun f hf=>List.mem_append_left _ hf
  apply withGraphValue lookupLiteral (v2 w (.succ i)) goal []
  intro y _ hy
  let Ψ:=Δ++[graph lookupLiteral (v2 w (.succ i)) (.var y)]
  have E2:∀ f∈Δ,f∈Ψ:=fun f hf=>List.mem_append_left _ hf
  have e:∀ f∈Γ,f∈Ψ:=fun f hf=>E2 f (E f hf)
  have hx' := weaken hx E2
  have rxy := stepsAt r w n i (.var x) (.var y) (weaken h e) (weaken lt e) hx' hy
  have vx := updateLookupOld (.succ n) b w v i (.var x) (weaken up e) hx'
    (ltSuccRight (weaken lt e))
  have vy := updateLookupOld (.succ n) b w v (.succ i) (.var y) (weaken up e) hy
    (ltSuccCongr (weaken lt e))
  exact (edgeRead r i v (.succ n) (.var x) (.var y) vx vy).mpr rxy

theorem stepsAppendLast (r:Relation 2)(w n a b v i:Term)
    (old:D T Γ (graph lookupLiteral (v2 w n) a))
    (up:D T Γ (graph witnessPush (v3 (.succ n) b w) v))
    (ab:D T Γ (r.compile (v2 a b)))
    (eq:D T Γ (.eq i n)):
    D T Γ ((edgeAt r).compile (v3 i v (.succ n))) := by
  have hx : D T Γ (graph lookupLiteral (v2 v n) a) :=
    updateLookupOld (.succ n) b w v n a up old (ltSuccFromEq (eqRefl n))
  have hy := updateLookupNew (.succ n) b w v up
  have vx : D T Γ (graph lookupLiteral (v2 v i) a) :=
    graphEqArgs lookupLiteral (v2 v n) (v2 v i) a
      (fun j=>Fin.cases (eqRefl _) (fun k=>Fin.cases (eqSymm eq) (fun z=>Fin.elim0 z) k) j) hx
  have vy : D T Γ (graph lookupLiteral (v2 v (.succ i)) b) :=
    graphEqArgs lookupLiteral (v2 v (.succ n)) (v2 v (.succ i)) b
      (fun j=>Fin.cases (eqRefl _) (fun k=>Fin.cases (congrSucc (eqSymm eq)) (fun z=>Fin.elim0 z) k) j) hy
  exact (edgeRead r i v (.succ n) a b vx vy).mpr ab

theorem stepsAppend (r:Relation 2)(w n a b v:Term)
    (h:D T Γ ((steps r).compile (v2 w n)))
    (old:D T Γ (graph lookupLiteral (v2 w n) a))
    (up:D T Γ (graph witnessPush (v3 (.succ n) b w) v))
    (ab:D T Γ (r.compile (v2 a b))):
    D T Γ ((steps r).compile (v2 v (.succ n))) := by
  apply allCompileIntroFresh _ _ []
  intro iv _ _ _
  apply introImp
  let i:=Term.var iv
  let Δ:=Γ++[beforeBound.compile (v3 i v (.succ n))]
  have ex:∀ f∈Γ,f∈Δ:=fun f hf=>List.mem_append_left _ hf
  let goal:=(edgeAt r).compile (v3 i v (.succ n))
  change D T Δ goal
  have lt : D T Δ (.lt i (.succ n)) := (beforeRead i v (.succ n)).mp (hyp (by simp [Δ]))
  have choices:D T Δ (.or (.lt i n) (.eq i n)) :=
    mp ((under T Δ).iff_mp (lift (.ax (.ltSucc i n)))) lt
  apply mp ((under T Δ).or_elim ?_ ?_) choices
  · apply introImp
    let Ψ:=Δ++[L2.Form.lt i n]
    have ex2:∀ f∈Γ,f∈Ψ:=fun f hf=>List.mem_append_left _ (ex f hf)
    exact stepsAppendOld r w n b v i (weaken h ex2) (weaken up ex2) (hyp (by simp))
  · apply introImp
    let Ψ:=Δ++[L2.Form.eq i n]
    have ex2:∀ f∈Γ,f∈Ψ:=fun f hf=>List.mem_append_left _ (ex f hf)
    exact stepsAppendLast r w n a b v i (weaken old ex2) (weaken up ex2) (weaken ab ex2) (hyp (by simp))

#print axioms stepsAppend
end L2Logic.Arithmetized.Trajectory
