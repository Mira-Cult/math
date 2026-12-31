import L2Logic.ArithmeticDifference
import L2Logic.ArithmeticRemainderUnique

/-! Actual arithmetic proof of an arbitrarily large common multiple
of every positive number through a given bound. No finite product code
or recursion-function totality is assumed. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.ACA0.Context
open L2Logic.L2 PALogic.Spec.PA PALogic.PAControls LogicCommon.Hilbert
variable {T : L2.Form→Prop} {Γ : List L2.Form}

theorem mulAssoc (a b c : Term) :
    L2Logic.ACA0.Derives T (.eq (.mul (.mul a b) c) (.mul a (.mul b c))) := by
  let x:=freshVar (a.vars++b.vars)
  have hx : x∉a.vars ∧ x∉b.vars := by
    simpa [x,List.mem_append] using freshVar_not_mem (a.vars++b.vars)
  let P (v : Term) := L2.Form.eq (.mul (.mul a b) v) (.mul a (.mul b v))
  let p:=P (.var x)
  have sub (v : Term) : p.subst0 x v=P v := by
    simp [p,P,L2.Form.subst0,Term.subst,term_subst_of_not_mem a x v hx.1,term_subst_of_not_mem b x v hx.2]
  have b0 : D T [] (p.subst0 x .zero) := by
    rw [sub]
    exact eqTrans (lift (.ax (.pa5 (.mul a b))))
      (eqSymm (eqTrans (congrMulRight a (lift (.ax (.pa5 b)))) (lift (.ax (.pa5 a)))))
  have st : D T [p] (p.subst0 x (.succ (.var x))) := by
    rw [sub]
    let v:=Term.var x
    have h : D T [p] (P v):=hyp (by simp [p,v])
    have l := congrAddLeft (.mul a b) h
    have r1 : D T [p] (.eq (.mul a (.mul b (.succ v))) (.mul a (.add (.mul b v) b))) :=
      congrMulRight a (lift (.ax (.pa6 b v)))
    have r2 : D T [p] (.eq (.mul a (.add (.mul b v) b)) (.add (.mul a (.mul b v)) (.mul a b))) :=
      lift (mulAdd a (.mul b v) b)
    exact eqTrans (eqTrans (lift (.ax (.pa6 (.mul a b) v))) l) (eqSymm (eqTrans r1 r2))
  have d : D T [] (.all0 x p) := induction trivial trivial trivial b0 st (by simp)
  have f := all0Elim d c trivial
  rw [sub] at f
  exact f

theorem ltAddRight {t u : Term} (h : D T Γ (.lt t u)) (w : Term) :
    D T Γ (.lt t (.add u w)) := by
  apply withDifference h
  intro d
  let Δ:=Γ++[.eq u (.add t (.succ (.var d)))]
  have e : D T Δ (.eq u (.add t (.succ (.var d)))):=hyp (by simp [Δ])
  have e1 := congrAddLeft w e
  have e2 : D T Δ (.eq (.add (.add t (.succ (.var d))) w) (.add t (.add (.succ (.var d)) w))) :=
    lift (addAssoc t (.succ (.var d)) w)
  have e3 : D T Δ (.eq (.add t (.add (.succ (.var d)) w)) (.add t (.succ (.add (.var d) w)))) :=
    congrAddRight t (liftPA (succ_add (.var d) w))
  have e4 : D T Δ (.eq (.add t (.succ (.add (.var d) w))) (.succ (.add t (.add (.var d) w)))) :=
    lift (.ax (.pa4 t (.add (.var d) w)))
  exact mp (ltRwRight t (eqSymm (eqTrans (eqTrans (eqTrans e1 e2) e3) e4)))
    (lift (ltAddSucc t (.add (.var d) w)))

def divides (k : Nat) (a b : Term) : L2.Form := .ex0 k (.eq b (.mul a (.var k)))
def commonBody (j k : Nat) (bound n C : Term) : L2.Form :=
  .and (.lt bound C) (.all0 j (.imp (.lt .zero (.var j))
    (.imp (.lt (.var j) (.succ n)) (divides k (.var j) C))))
def commonStatement (z j k : Nat) (bound n : Term) : L2.Form :=
  .ex0 z (commonBody j k bound n (.var z))

theorem dividesIntro {k : Nat} {a b w : Term} (ha : k∉a.vars) (hb : k∉b.vars)
    (d : D T Γ (.eq b (.mul a w))) : D T Γ (divides k a b) := by
  apply ex0Intro (s:=w)
  · trivial
  · simpa [L2.Form.subst0,Term.subst,term_subst_of_not_mem a k w ha,term_subst_of_not_mem b k w hb] using d

theorem commonIntro {z j k : Nat} {bound n C : Term}
    (hzj : z≠j) (hzk : z≠k) (hzb : z∉bound.vars) (hzn : z∉n.vars)
    (hjC : j∉C.vars) (hkC : k∉C.vars)
    (d : D T Γ (commonBody j k bound n C)) : D T Γ (commonStatement z j k bound n) := by
  apply ex0Intro (s:=C)
  · simp [commonBody,divides,L2.Form.and,L2.Form.ex0,SafeSubst0,hjC,hkC]
  · simpa [commonBody,divides,L2.Form.and,L2.Form.ex0,L2.Form.subst0,Term.subst,
      term_subst_of_not_mem bound z C hzb,term_subst_of_not_mem n z C hzn,Ne.symm hzj,Ne.symm hzk] using d

/-- Fresh indices witnessing the actual common multiple theorem. -/
theorem commonMultiple (bound n : Term) (avoid : List Nat) :
    ∃ z j k : Nat, z≠j ∧ z≠k ∧ j≠k ∧ z∉avoid ∧ j∉avoid ∧ k∉avoid ∧
      L2Logic.ACA0.Derives T (commonStatement z j k bound n) := by
  let vs:=bound.vars++n.vars++avoid
  let x:=freshVar vs
  let z:=x+1
  let j:=x+2
  let k:=x+3
  have hfree (d : Nat) (hx : x≤d) : d∉vs := by
    intro h; have e:=le_maxVar h
    change maxVar vs+1≤d at hx
    omega
  have fx : x∉bound.vars := fun h=>hfree x (by omega) (by simp [vs,h])
  have fzb : z∉bound.vars := fun h=>hfree z (by omega) (by simp [vs,h])
  have fzn : z∉n.vars := fun h=>hfree z (by omega) (by simp [vs,h])
  have fjb : j∉bound.vars := fun h=>hfree j (by omega) (by simp [vs,h])
  have fjn : j∉n.vars := fun h=>hfree j (by omega) (by simp [vs,h])
  have fkb : k∉bound.vars := fun h=>hfree k (by omega) (by simp [vs,h])
  have fkn : k∉n.vars := fun h=>hfree k (by omega) (by simp [vs,h])
  have xz : x≠z:=by omega
  have xj : x≠j:=by omega
  have xk : x≠k:=by omega
  have zj : z≠j:=by omega
  have zk : z≠k:=by omega
  have jk : j≠k:=by omega
  let P (v : Term) := commonStatement z j k bound v
  let p:=P (.var x)
  have sub (v : Term) : p.subst0 x v=P v := by
    simp [p,P,commonStatement,commonBody,divides,L2.Form.and,L2.Form.ex0,L2.Form.subst0,Term.subst,
      term_subst_of_not_mem bound x v fx,Ne.symm xz,Ne.symm xj,Ne.symm xk]
  have base : D T [] (p.subst0 x .zero) := by
    rw [sub]
    apply commonIntro (C:=.succ bound) zj zk fzb (by simp [Term.vars]) fjb fkb
    let H:=under T []
    have hb : D T [] (.lt bound (.succ bound)) := liftPA (lt_succ_self bound)
    apply H.and_intro hb
    apply gen0 _ (by simp)
    apply introImp
    apply introImp
    let Δ:=[L2.Form.lt .zero (.var j),L2.Form.lt (.var j) (.succ .zero)]
    let H':=under T Δ
    have pos : D T Δ (.lt .zero (.var j)):=hyp (by simp [Δ])
    have le : D T Δ (.lt (.var j) (.succ .zero)):=hyp (by simp [Δ])
    have cases : D T Δ (.or (.lt (.var j) .zero) (.eq (.var j) .zero)) :=
      H'.mp (H'.iff_mp (lift (.ax (.ltSucc (.var j) .zero)))) le
    have l : D T Δ (.imp (.lt (.var j) .zero) (divides k (.var j) (.succ bound))) :=
      H'.mp (H'.ex_falso _ _) (lift (.ax (.ltZero (.var j))))
    have r : D T Δ (.imp (.eq (.var j) .zero) (divides k (.var j) (.succ bound))) := by
      apply introImp
      let D' := Δ++[.eq (.var j) .zero]
      let K:=under T D'
      have eq : D T D' (.eq (.var j) .zero):=hyp (by simp [D'])
      have bad : D T D' (.lt .zero .zero):=
        mp (ltRwRight .zero eq) (weaken pos (fun f hf=>List.mem_append_left _ hf))
      exact K.mp (K.mp (K.ex_falso _ _) (lift (.ax (.ltZero .zero)))) bad
    exact H'.mp (H'.or_elim l r) cases
  have step : D T [p] (p.subst0 x (.succ (.var x))) := by
    rw [sub]
    let v:=Term.var x
    let C:=Term.var z
    let b:=commonBody j k bound v C
    let C' := Term.mul C (.succ v)
    let goal:=P (.succ v)
    have d : D T [p] p:=hyp (by simp)
    apply ex0Elim d
    · let Δ:=[p]++[b]
      let H:=under T Δ
      have db : D T Δ b:=hyp (by simp [Δ])
      have hbound : D T Δ (.lt bound C):=H.mp (H.and_left _ _) db
      have hmul : D T Δ (.all0 j (.imp (.lt .zero (.var j))
          (.imp (.lt (.var j) (.succ v)) (divides k (.var j) C)))):=H.mp (H.and_right _ _) db
      have eq : D T Δ (.eq C' (.add C (.mul C v))) :=
        eqTrans (lift (.ax (.pa6 C v))) (lift (addComm (.mul C v) C))
      have newbound : D T Δ (.lt bound C') :=
        mp (ltRwRight bound (eqSymm eq)) (ltAddRight hbound (.mul C v))
      apply commonIntro (C:=C') zj zk fzb (by simp [Term.vars,Ne.symm xz])
        (by simp [C',C,v,Term.vars,Ne.symm zj,Ne.symm xj])
        (by simp [C',C,v,Term.vars,Ne.symm zk,Ne.symm xk])
      apply H.and_intro newbound
      apply gen0
      · apply introImp
        apply introImp
        let pos:=L2.Form.lt .zero (.var j)
        let le:=L2.Form.lt (.var j) (.succ (.succ v))
        let D':=Δ++[pos]++[le]
        let K:=under T D'
        let old:=L2.Form.lt (.var j) (.succ v)
        let equal:=L2.Form.eq (.var j) (.succ v)
        let target:=divides k (.var j) C'
        have hl : D T D' le:=hyp (by simp [D'])
        have hp : D T D' pos:=hyp (by simp [D'])
        have hcases : D T D' (.or old equal) :=
          K.mp (K.iff_mp (lift (.ax (.ltSucc (.var j) (.succ v))))) hl
        have l : D T D' (.imp old target) := by
          apply introImp
          let D'':=D'++[old]
          have oldMul : D T D'' (.all0 j (.imp pos (.imp old (divides k (.var j) C)))) :=
            weaken hmul (by intro f hf; exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hf)))
          have hdiv : D T D'' (divides k (.var j) C) :=
            mp (mp (all0Self oldMul) (weaken hp (fun f hf=>List.mem_append_left _ hf))) (hyp (by simp [D'']))
          let body := L2.Form.eq C (.mul (.var j) (.var k))
          have br : D T (D''++[body]) target := by
            have eq1 : D T (D''++[body]) body := hyp (by simp)
            have eq2 := eqTrans (congrMulLeft (.succ v) eq1) (lift (mulAssoc (.var j) (.var k) (.succ v)))
            exact dividesIntro (by simp [Term.vars,Ne.symm jk])
              (by simp [C',C,v,Term.vars,Ne.symm zk,Ne.symm xk]) eq2
          exact ex0Elim hdiv br (by
            intro f hf
            simp only [D',Δ,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hf
            rcases hf with ((((rfl|rfl)|rfl)|rfl)|rfl)
            all_goals simp [p,P,b,commonStatement,commonBody,divides,L2.Form.ex0,L2.Form.and,L2.Form.freeNumVars,
              Term.vars,pos,le,old,C,v,fkb,Ne.symm zk,Ne.symm jk,Ne.symm xk])
            (by simp [target,divides,L2.Form.ex0,L2.Form.freeNumVars])
        have r : D T D' (.imp equal target) := by
          apply introImp
          let D'':=D'++[equal]
          have eq1 : D T D'' equal := hyp (by simp [D''])
          have eq2 : D T D'' (.eq C' (.mul (.var j) C)) :=
            eqTrans (lift (mulComm C (.succ v))) (congrMulLeft C (eqSymm eq1))
          exact dividesIntro (by simp [Term.vars,Ne.symm jk])
            (by simp [C',C,v,Term.vars,Ne.symm zk,Ne.symm xk]) eq2
        exact K.mp (K.or_elim l r) hcases
      · intro f hf
        simp only [Δ,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hf
        rcases hf with rfl|rfl <;>
          simp [p,P,b,commonStatement,commonBody,divides,L2.Form.ex0,L2.Form.and,L2.Form.freeNumVars,Term.vars,fjb,C,Ne.symm zj]
    · intro f hf
      have e : f=p:=by simpa using hf
      subst f
      simp [p,P,commonStatement,L2.Form.ex0,L2.Form.freeNumVars]
    · simp [P,commonStatement,L2.Form.ex0,L2.Form.freeNumVars]
  have d : D T [] (.all0 x p) := induction
    (by simp [p,P,commonStatement,commonBody,divides,L2.Form.ex0,L2.Form.and,IsArith])
    (by simp [p,P,commonStatement,commonBody,divides,L2.Form.ex0,L2.Form.and,SafeSubst0,Term.vars])
    (by simp [p,P,commonStatement,commonBody,divides,L2.Form.ex0,L2.Form.and,SafeSubst0,Term.vars,
      Ne.symm xz,Ne.symm xj,Ne.symm xk]) base step (by simp)
  have h:=all0Elim d n (by simp [p,P,commonStatement,commonBody,divides,L2.Form.ex0,L2.Form.and,SafeSubst0,fzn,fjn,fkn])
  rw [sub] at h
  exact ⟨z,j,k,zj,zk,jk,fun h=>hfree z (by omega) (by simp [vs,h]),
    fun h=>hfree j (by omega) (by simp [vs,h]),fun h=>hfree k (by omega) (by simp [vs,h]),h⟩

#print axioms mulAssoc
#print axioms ltAddRight
#print axioms commonMultiple
end L2Logic.ACA0.Context
