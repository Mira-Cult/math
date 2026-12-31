import L2Logic.StrongInduction

/-! Least-number principle in the original object arithmetic-induction
calculus. A fresh output variable names the witness; all guards are
literal formula arithmetical/capture/freshness checks. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.ACA0.Context
open L2Logic.L2 PALogic.Spec.PA LogicCommon.Hilbert
variable {T : L2.Form→Prop} {Γ : List L2.Form}

def leastFormula (x y : Nat) (p : L2.Form) : L2.Form :=
  .ex0 y (.and (p.subst0 x (.var y)) (indPrefix x y (.neg p)))

theorem safeNumSuccSelf (x : Nat) (p : L2.Form) : SafeSubst0 x (.succ (.var x)) p := by
  induction p <;> simp_all [SafeSubst0,Term.vars] <;> exact Decidable.em _

/-- Actual least-witness principle for an arithmetical formula.
The two external variable names and their literal freshness conditions
make the original calculus's conservative capture guards explicit. -/
theorem leastWitness {x y : Nat} {p : L2.Form}
    (xy : x≠y) (arith : IsArith p) (yf : y∉p.freeNumVars)
    (safeY : SafeSubst0 x (.var y) p)
    (freshX : ∀ f∈Γ,x∉f.freeNumVars) (freshY : ∀ f∈Γ,y∉f.freeNumVars)
    (closedX : x∉(leastFormula x y p).freeNumVars)
    (d : D T Γ (.ex0 y (p.subst0 x (.var y)))) :
    D T Γ (leastFormula x y p) := by
  let Q:=leastFormula x y p
  let pY:=p.subst0 x (.var y)
  let pref:=indPrefix x y (.neg p)
  let H:=under T Γ
  have closedY : y∉Q.freeNumVars := by simp [Q,leastFormula,L2.Form.ex0,L2.Form.freeNumVars]
  apply H.mp (H.clavius Q)
  apply introImp
  let Δ:=Γ++[.neg Q]
  let K:=under T Δ
  have fx : ∀ f∈Δ,x∉f.freeNumVars := by
    intro f hf
    rcases List.mem_append.mp hf with h|h
    · exact freshX f h
    · have e : f=.neg Q:=by simpa using h
      subst f; exact closedX
  have fy : ∀ f∈Δ,y∉f.freeNumVars := by
    intro f hf
    rcases List.mem_append.mp hf with h|h
    · exact freshY f h
    · have e : f=.neg Q:=by simpa using h
      subst f; exact closedY
  have step : D T Δ (.all0 y (.imp pref (.neg pY))) := by
    apply gen0 _ fy
    apply introImp
    let Δ':=Δ++[pref]
    let K':=under T Δ'
    have negQ : D T Δ' (.neg Q):=hyp (by simp [Δ',Δ])
    have implication : D T Δ' (.imp pY Q) := by
      apply introImp
      let D'':=Δ'++[pY]
      let K'':=under T D''
      have a : D T D'' pY:=hyp (by simp [D''])
      have b : D T D'' pref := hyp (by simp [D'',Δ'])
      have body : D T D'' (.and pY pref):=K''.and_intro a b
      exact ex0Intro (s:=.var y) (safeNumSelf _ _) (by simpa only [substNumSelf] using body)
    exact K'.mp (K'.contrapos implication) negQ
  have allFalse : D T Δ (.all0 y (.neg pY)) := strongInduction (p:=.neg p) xy arith yf fy fx safeY
    (safeNumSuccSelf y (.neg p)) step
  have ex : D T Δ (.ex0 y pY) := weaken d (fun f hf=>List.mem_append_left _ hf)
  exact K.mp (K.mp (K.ex_falso _ _) ex) allFalse

#print axioms leastWitness
end L2Logic.ACA0.Context
