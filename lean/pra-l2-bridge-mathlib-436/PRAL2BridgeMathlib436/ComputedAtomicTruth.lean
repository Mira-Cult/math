import PRAL2BridgeMathlib436.LiteralAxiomPropositional

/-! Compositional truth of arbitrary computed atomic formulas is
equivalent to the literal numeric equality/order test. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.CodedOmega.Literal.L2Transfer
open L2Logic.L2 L2Logic.ACA0.Context L2Logic.Arithmetized PALogic.Spec.PA PALogic.PRRepresentation Aperture.Bridge Aperture.Code
open Aperture.PRA Aperture.PRA.Packed
open scoped Aperture.PRA.Packed
open LogicCommon.Hilbert ModelArithmetic
variable {T : L2.Form→Prop} {Γ : List L2.Form}
attribute [local instance] Classical.propDecidable

def atomTest {m : Nat} (t : Nat) (a p q : PR m) : PR m :=
  if t=0 then eqIf (termEvalPR a p) (termEvalPR a q) (constant 1) .zero
  else ltIf (termEvalPR a p) (termEvalPR a q) (constant 1) .zero

theorem atomTestM {m : Nat} {M : Type} [Ops M] [Model M]
    (t : Nat) (a p q : PR m) (xs : Fin m→M) :
    eval (atomTest t a p q) xs=
      if (if t=0 then termEvalM (eval a xs) (eval p xs)=termEvalM (eval a xs) (eval q xs)
      else termEvalM (eval a xs) (eval p xs)<ₚtermEvalM (eval a xs) (eval q xs)) then O else Z := by
  by_cases ht:t=0
  · simp only [atomTest,ht,ite_true,eqIfE',termEvalPR,twoE,constE,Equations.zero,termEvalM];rfl
  · simp only [atomTest,ht,ite_false]
    have e : eval (termEvalPR a p) xs=termEvalM (eval a xs) (eval p xs):=by rw [termEvalPR,twoE];rfl
    have f : eval (termEvalPR a q) xs=termEvalM (eval a xs) (eval q xs):=by rw [termEvalPR,twoE];rfl
    rcases leOrLt (eval (termEvalPR a q) xs) (eval (termEvalPR a p) xs) with le|lt
    · have no : ¬eval (termEvalPR a p) xs<ₚeval (termEvalPR a q) xs := fun h=>notLT _ (leTrans h le)
      rw [ltIfNo _ _ _ _ _ le,Equations.zero]
      rw [←e,←f];simp [no]
    · rw [ltIfYes _ _ _ _ _ lt,constE,←e,←f];simp [lt,O];rfl

theorem atomTestOne {m : Nat} (t : Nat) (a p q : PR m) (ts : Fin m→Term)
    (law : ∀ (M : Type) [Ops M] [Model M],∀ xs : Fin m→M,
      if t=0 then termEvalM (eval a xs) (eval p xs)=termEvalM (eval a xs) (eval q xs)
      else termEvalM (eval a xs) (eval p xs)<ₚtermEvalM (eval a xs) (eval q xs)) :
    D T Γ (graph (atomTest t a p q) ts (.num 1)) := by
  apply (graphFromModelEquality (atomTest t a p q) (constant 1) ?_ ts (.num 1)).mpr
  · exact graphCompIntro .succ (fun _=>.zero) ts (fun _=>.zero) _ (fun _=>eqRefl _) (eqRefl _)
  · intro M _ _ xs
    rw [atomTestM,constE]
    have h:=law M xs
    rw [ite_eq_left h];rfl

theorem atomTestComp {m : Nat} (t : Nat) (a b p q : PR m) (ts : Fin m→Term) (av bv pv qv : Term)
    (da : D T Γ (graph a ts av)) (db : D T Γ (graph b ts bv))
    (dp : D T Γ (graph p ts pv)) (dq : D T Γ (graph q ts qv)) :
    D T Γ (graph (atomTest t a p q) ts (.num 1)) ↔
    D T Γ (graph (atomTest t (.proj 0 : PR 4) (.proj 2) (.proj 3)) (terms4 av bv pv qv) (.num 1)) := by
  let f:=atomTest t (.proj 0 : PR 4) (.proj 2) (.proj 3)
  let gs : Fin 4→PR m := Fin.cases a (Fin.cases b (Fin.cases p (Fin.cases q Fin.elim0)))
  have h : ∀ (M : Type) [Ops M] [Model M],∀ xs : Fin m→M,eval (atomTest t a p q) xs=eval (.comp f gs) xs := by
    intro M _ _ xs
    change eval (atomTest t a p q) xs=eval (.comp (atomTest t (.proj 0 : PR 4) (.proj 2) (.proj 3)) gs) xs
    rw [Equations.comp,atomTestM,atomTestM,Equations.proj,Equations.proj,Equations.proj]
    rfl
  exact (graphFromModelEquality _ _ h ts (.num 1)).trans (graphCompValues f gs ts (terms4 av bv pv qv) (.num 1)
    (fun i=>Fin.cases da (fun j=>Fin.cases db (fun k=>Fin.cases dp (fun l=>Fin.cases dq (fun z=>Fin.elim0 z) l) k) j) i))

theorem computedAtomTruth {m : Nat} {R S : Nat} (h : InstanceRules T Γ R S)
    (tag : Nat) (ht : tag=0∨tag=1) (a b p q : PR m) (ts : Fin m→Term)
    (vp : D T Γ ((termValid p).compile ts)) (vq : D T Γ ((termValid q).compile ts)) :
    D T Γ ((satCode S (code2 tag p q) a b).compile ts) ↔
    D T Γ (graph (atomTest tag a p q) ts (.num 1)) := by
  let gs : Fin 4→PR m:=Fin.cases a (Fin.cases b (Fin.cases p (Fin.cases q Fin.elim0)))
  have branch {Δ : List L2.Form} (ext : ∀ f∈Γ,f∈Δ) (zs : Fin 4→Term)
      (ds : ∀ i,D T Δ (graph (gs i) ts (zs i))) (c : Nat)
      (dc : D T (Δ++[graph (code2 tag p q) ts (.var c)]) (graph (code2 tag p q) ts (.var c))) :
      D T (Δ++[graph (code2 tag p q) ts (.var c)]) ((satCode S (code2 tag p q) a b).compile ts) ↔
      D T (Δ++[graph (code2 tag p q) ts (.var c)]) (graph (atomTest tag a p q) ts (.num 1)) := by
    let E:=Δ++[graph (code2 tag p q) ts (.var c)]
    have ext' : ∀ f∈Δ,f∈E:=fun f h=>List.mem_append_left _ h
    let av:=zs 0;let bv:=zs 1;let pv:=zs 2;let qv:=zs 3
    have da:D T E (graph a ts av):=weaken (ds 0) ext'
    have db:D T E (graph b ts bv):=weaken (ds 1) ext'
    have dp:D T E (graph p ts pv):=weaken (ds 2) ext'
    have dq:D T E (graph q ts qv):=weaken (ds 3) ext'
    let A:=terms4 av bv pv qv
    have vP: D T E ((termValid (.proj 2 : PR 4)).compile A):=
      (termValidValue (.proj 2) A pv (eqRefl _)).mpr ((termValidValue p ts pv dp).mp (weaken vp (fun f h=>ext' _ (ext _ h))))
    have vQ: D T E ((termValid (.proj 3 : PR 4)).compile A):=
      (termValidValue (.proj 3) A qv (eqRefl _)).mpr ((termValidValue q ts qv dq).mp (weaken vq (fun f h=>ext' _ (ext _ h))))
    have code : D T E (graph (code2 tag (.proj 2 : PR 4) (.proj 3)) A (.var c)) :=
      (tagPairValue tag p q ts pv qv (.var c) av bv dp dq).mp dc
    have satEq := (satValue S (code2 tag p q) a b ts (.var c) av bv dc da db).trans
      (satValue S (code2 tag (.proj 2 : PR 4) (.proj 3)) (.proj 0) (.proj 1) A (.var c) av bv code (eqRefl _) (eqRefl _)).symm
    let H:=under T E
    let hi:=h.weaken (fun f h=>ext' _ (ext _ h))
    have eq : D T E ((satCode S (code2 tag (.proj 2 : PR 4) (.proj 3)) (.proj 0) (.proj 1)).compile A) ↔
        D T E (graph (atomTest tag (.proj 0 : PR 4) (.proj 2) (.proj 3)) A (.num 1)) := by
      rcases ht with rfl|rfl
      · have raw:=mp (hi.eq A) (H.and_intro vP vQ)
        exact ⟨fun d=>H.mp (H.iff_mp raw) d,fun d=>H.mp (H.iff_mpr raw) d⟩
      · have raw:=mp (hi.lt A) (H.and_intro vP vQ)
        exact ⟨fun d=>H.mp (H.iff_mp raw) d,fun d=>H.mp (H.iff_mpr raw) d⟩
    exact satEq.trans (eq.trans (atomTestComp tag a b p q ts av bv pv qv da db dp dq).symm)
  constructor
  · intro d
    apply withGraphValues gs ts _
    intro Δ zs ext ds
    apply withGraphValue (code2 tag p q) ts _ []
    intro c _ dc
    exact (branch ext zs ds c dc).mp (weaken d (fun f h=>List.mem_append_left _ (ext _ h)))
  · intro d
    apply withGraphValues gs ts _
    intro Δ zs ext ds
    apply withGraphValue (code2 tag p q) ts _ []
    intro c _ dc
    exact (branch ext zs ds c dc).mpr (weaken d (fun f h=>List.mem_append_left _ (ext _ h)))

#print axioms computedAtomTruth
#print axioms atomTestOne
end L2Logic.CodedOmega.Literal.L2Transfer
