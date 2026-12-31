import PRAL2BridgeMathlib436.LiteralFormulaScopeAtomic

/-! Membership-atomic satisfaction invariance, including the genuine
lookup of the coded set assignment. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.CodedOmega.Literal.L2Transfer
open L2Logic.L2 L2Logic.ACA0.Context L2Logic.Arithmetized PALogic.Spec.PA PALogic.PRRepresentation Aperture.Bridge Aperture.Code
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open scoped Aperture.PRA.Packed
open ModelArithmetic LogicCommon.Hilbert
variable {T : L2.Form→Prop} {Γ : List L2.Form}
local notation "pair" => Aperture.Code.pair

theorem computedMemTruth {m : Nat} {R S : Nat} (h : InstanceRules T Γ R S)
    (a b p q : PR m) (ts : Fin m→Term) (vp:D T Γ ((termValid p).compile ts)) :
    D T Γ ((satCode S (code2 2 p q) a b).compile ts) ↔ D T Γ ((rowCode R (lookupPR b q) (termEvalPR a p)).compile ts) := by
  let gs : Fin 4→PR m:=Fin.cases a (Fin.cases b (Fin.cases p (Fin.cases q Fin.elim0)))
  have branch {Δ : List L2.Form} (ext : ∀ f∈Γ,f∈Δ) (zs : Fin 4→Term)
      (ds : ∀ i,D T Δ (graph (gs i) ts (zs i))) (c : Nat)
      (dc:D T (Δ++[graph (code2 2 p q) ts (.var c)]) (graph (code2 2 p q) ts (.var c))) :
      D T (Δ++[graph (code2 2 p q) ts (.var c)]) ((satCode S (code2 2 p q) a b).compile ts) ↔
      D T (Δ++[graph (code2 2 p q) ts (.var c)]) ((rowCode R (lookupPR b q) (termEvalPR a p)).compile ts) := by
    let E:=Δ++[graph (code2 2 p q) ts (.var c)]
    have ext' : ∀ f∈Δ,f∈E:=fun f h=>List.mem_append_left _ h
    let av:=zs 0;let bv:=zs 1;let pv:=zs 2;let qv:=zs 3
    have da:D T E (graph a ts av):=weaken (ds 0) ext'
    have db:D T E (graph b ts bv):=weaken (ds 1) ext'
    have dp:D T E (graph p ts pv):=weaken (ds 2) ext'
    have dq:D T E (graph q ts qv):=weaken (ds 3) ext'
    let raw:=terms4 av bv pv qv
    have valid : D T E ((termValid (.proj 2 : PR 4)).compile raw) :=
      (termValidValue (.proj 2) raw pv (eqRefl _)).mpr ((termValidValue p ts pv dp).mp (weaken vp (fun f h=>ext' _ (ext _ h))))
    have code : D T E (graph (code2 2 (.proj 2 : PR 4) (.proj 3)) raw (.var c)):=
      (tagPairValue 2 p q ts pv qv (.var c) av bv dp dq).mp dc
    have sat:=satValue S (code2 2 p q) a b ts (.var c) av bv dc da db
    have rs:=satValue S (code2 2 (.proj 2 : PR 4) (.proj 3)) (.proj 0) (.proj 1) raw (.var c) av bv code (eqRefl _) (eqRefl _)
    let f : PR 4:=pair (lookupPR (.proj 1) (.proj 3)) (termEvalPR (.proj 0) (.proj 2))
    have fe:composeInputs f gs=pair (lookupPR b q) (termEvalPR a p):=by
      simp only [f,lookupPR,termEvalPR,composeInputPair,composeInputTwo,composeInputs]
      rfl
    have rr:=Relation.memComposeInputs (T:=T) (Γ:=E) f gs ts raw R (fun i=>Fin.cases da (fun j=>Fin.cases db (fun k=>Fin.cases dp (fun l=>Fin.cases dq (fun z=>Fin.elim0 z) l) k) j) i)
    rw [fe] at rr
    let H:=under T E
    have cl: D T E (.iff ((satCode S (code2 2 (.proj 2 : PR 4) (.proj 3)) (.proj 0) (.proj 1)).compile raw)
      ((rowCode R (lookupPR (.proj 1 : PR 4) (.proj 3)) (termEvalPR (.proj 0) (.proj 2))).compile raw)) :=
        mp ((h.weaken (fun f h=>ext' _ (ext _ h))).mem raw) valid
    constructor
    · intro d
      exact rr.mpr (mp (H.iff_mp cl) (rs.mpr (sat.mp d)))
    · intro d
      exact sat.mpr (rs.mp (mp (H.iff_mpr cl) (rr.mp d)))
  constructor
  · intro d
    apply withGraphValues gs ts _
    intro Δ zs ext ds
    apply withGraphValue (code2 2 p q) ts _ []
    intro c _ dc
    exact (branch ext zs ds c dc).mp (weaken d (fun f h=>List.mem_append_left _ (ext _ h)))
  · intro d
    apply withGraphValues gs ts _
    intro Δ zs ext ds
    apply withGraphValue (code2 2 p q) ts _ []
    intro c _ dc
    exact (branch ext zs ds c dc).mpr (weaken d (fun f h=>List.mem_append_left _ (ext _ h)))

theorem scopeMemValid (ts : Fin 5→Term) (ok:D T Γ (graph scopeMain ts (.num 1)))
    (te:D T Γ (graph (formTagTest scopeP 2) ts (.num 1))) : D T Γ ((termValid scopeLeft).compile ts) := by
  apply graphFromModelPredicateImp2 _ _ _ ?_ ts ok te
  intro M _ _ xs hh htag
  apply (termValidModel _ _).mpr
  rw [scopeLeft,formLeft,formBody,oneE,oneE,scopeP,Equations.proj]
  exact (scopeMem _ _ _ _ _ (scopeMainRead xs hh) (scopeTagRead 2 xs htag)).1

theorem scopeMemPayload (R : Nat) (ts : Fin 5→Term)
    (ok:D T Γ (graph scopeMain ts (.num 1))) (te:D T Γ (graph (formTagTest scopeP 2) ts (.num 1))) :
    D T Γ ((rowCode R (lookupPR scopeB scopeRight) (termEvalPR scopeA scopeLeft)).compile ts) ↔
      D T Γ ((rowCode R (lookupPR scopeD scopeRight) (termEvalPR scopeC scopeLeft)).compile ts) := by
  let f:=pair (lookupPR scopeB scopeRight) (termEvalPR scopeA scopeLeft)
  let g:=pair (lookupPR scopeD scopeRight) (termEvalPR scopeC scopeLeft)
  let r:=andPR scopeMain (formTagTest scopeP 2)
  have rr : D T Γ (graph r ts (.num 1)) := by
    apply graphFromModelPredicateImp2 _ _ _ ?_ ts ok te
    intro M _ _ xs a b
    simp only [r,andPRModel,b]
    rw [ite_eq_right (show eval scopeMain xs≠Z from fun h=>Equations.nz Z (a.symm.trans h))]
  have law : ∀ (M : Type) [Ops M] [Model M],∀ xs : Fin 5→M,eval r xs=O→eval f xs=eval g xs := by
    intro M _ _ xs hh
    have hn:eval scopeMain xs≠Z:=by intro e;simp only [r,andPRModel,e,ite_true] at hh;exact Equations.nz Z hh.symm
    have ha:eval scopeMain xs=O:=by
      rcases scopeGuardBoolean (.proj 4 : PR 5) (.proj 3) (.proj 2) (.proj 1) (.proj 0) xs with hz|ho
      · exact False.elim (hn hz)
      · exact ho
    have hb:eval (formTagTest scopeP 2) xs=O:=by simpa only [r,andPRModel,ite_eq_right hn] using hh
    have facts:=scopeMem _ _ _ _ _ (scopeMainRead xs ha) (scopeTagRead 2 xs hb)
    simp only [f,g,pairE,lookupPR,termEvalPR,twoE,scopeB,scopeD,scopeA,scopeC,scopeLeft,scopeRight,formLeft,formRight,formBody,oneE,scopeP,Equations.proj]
    change pairN (lookupM (xs 2) (G (G (xs 4)))) (termEvalM (xs 3) (F (G (xs 4))))=_
    rw [facts.2.1,facts.2.2];rfl
  constructor
  · intro d
    apply withGraphValue f ts _ []
    intro y _ dy
    let Δ:=Γ++[graph f ts (.var y)]
    have ext : ∀ q∈Γ,q∈Δ:=fun q h=>List.mem_append_left _ h
    have gy: D T Δ (graph g ts (.var y)):=(graphConditionalEquality r f g law ts (.var y) (weaken rr ext)).mp dy
    exact (Relation.memCompileValue g ts R (.var y) gy).mpr ((Relation.memCompileValue f ts R (.var y) dy).mp (weaken d ext))
  · intro d
    apply withGraphValue f ts _ []
    intro y _ dy
    let Δ:=Γ++[graph f ts (.var y)]
    have ext : ∀ q∈Γ,q∈Δ:=fun q h=>List.mem_append_left _ h
    have gy: D T Δ (graph g ts (.var y)):=(graphConditionalEquality r f g law ts (.var y) (weaken rr ext)).mp dy
    exact (Relation.memCompileValue f ts R (.var y) dy).mpr ((Relation.memCompileValue g ts R (.var y) gy).mp (weaken d ext))

theorem scopeMemTruth {R S : Nat} (h:InstanceRules T Γ R S) (p a b c d : Term)
    (ok:D T Γ (graph scopeMain (scopeArgs p a b c d) (.num 1)))
    (te:D T Γ (graph (formTagTest scopeP 2) (scopeArgs p a b c d) (.num 1))) :
    D T Γ (satAt S p a b) ↔ D T Γ (satAt S p c d) := by
  let ts:=scopeArgs p a b c d
  have cv:=scopeCode2Value 2 p a b c d te
  have vl:=scopeMemValid ts ok te
  have l:=satValue S (code2 2 scopeLeft scopeRight) scopeA scopeB ts p a b cv (eqRefl _) (eqRefl _)
  have r:=satValue S (code2 2 scopeLeft scopeRight) scopeC scopeD ts p c d cv (eqRefl _) (eqRefl _)
  exact l.symm.trans ((computedMemTruth h scopeA scopeB scopeLeft scopeRight ts vl).trans
    ((scopeMemPayload R ts ok te).trans ((computedMemTruth h scopeC scopeD scopeLeft scopeRight ts vl).symm.trans r)))

#print axioms computedMemTruth
#print axioms scopeMemTruth
end L2Logic.CodedOmega.Literal.L2Transfer
