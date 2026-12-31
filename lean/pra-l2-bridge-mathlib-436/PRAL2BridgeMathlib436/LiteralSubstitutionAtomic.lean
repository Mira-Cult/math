import PRAL2BridgeMathlib436.LiteralSubstitutionChild
import PRAL2BridgeMathlib436.LiteralSubstitutionAtomicModel

/-! Literal satisfaction substitution for original arithmetic atoms
and the membership atom. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.CodedOmega.Literal.L2Transfer
open L2Logic.L2 L2Logic.ACA0.Context L2Logic.Arithmetized PALogic.Spec.PA PALogic.PRRepresentation Aperture.Bridge Aperture.Code LogicCommon.Hilbert
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open scoped Aperture.PRA.Packed
open ModelArithmetic
variable {T : L2.Form→Prop} {Γ : List L2.Form}
attribute [local instance] Classical.propDecidable
local notation "pair" => Aperture.Code.pair

def subTagGuard (num : Bool) (tag : Nat) : PR 5 :=
  andPR (isEqPR (subGuard num subP subX subT) (constant 1)) (formTagTest subP tag)

theorem subTagGuardRead {M : Type} [Ops M] [Model M] (num : Bool) (tag : Nat) (xs : Fin 5→M)
    (h:eval (subTagGuard num tag) xs=O) : subSafeInputs num (xs 4) (xs 3) (xs 2) ∧ F (xs 4)=lit tag := by
  rw [subTagGuard,andPRModel,isEqPRModel,constE] at h
  have a:eval (subGuard num subP subX subT) xs=lit 1:=by
    by_contra ne
    rw [ite_eq_right ne,ite_eq_left rfl] at h
    exact Equations.nz Z h.symm
  rw [a,ite_eq_left rfl,ite_eq_right (Equations.nz (Z:M))] at h
  refine ⟨?_,?_⟩
  · have e:eval (subGuard num subP subX subT) xs=O:=a
    have r:=(subGuardIff num subP subX subT xs).mp e
    simpa only [subP,subX,subT,Equations.proj] using r
  · have r:=(formTagTestIff subP tag xs).mp h
    simpa only [subP,Equations.proj] using r

theorem subTagGuardProof (num : Bool) (tag : Nat) (ts : Fin 5→Term)
    (ok:D T Γ (graph (subGuard num subP subX subT) ts (.num 1))) (te:D T Γ (graph (formTagTest subP tag) ts (.num 1))) :
    D T Γ (graph (subTagGuard num tag) ts (.num 1)) := by
  apply graphFromModelPredicateImp2 _ _ _ ?_ ts ok te
  intro M _ _ xs h t
  rw [subTagGuard,andPRModel,isEqPRModel,constE,h]
  rw [ite_eq_left (show (O:M)=lit 1 from rfl),ite_eq_right (Equations.nz (Z:M))]
  exact t

theorem memConditionalEq {m : Nat} (R : Nat) (g f q : PR m) (ts : Fin m→Term)
    (guard:D T Γ (graph g ts (.num 1)))
    (law : ∀ (M : Type) [Ops M] [Model M],∀ xs : Fin m→M,eval g xs=O→eval f xs=eval q xs) :
    D T Γ ((Relation.mem R f).compile ts) ↔ D T Γ ((Relation.mem R q).compile ts) := by
  constructor
  · intro d
    apply withGraphValue f ts _ []
    intro y _ dy
    let Δ:=Γ++[graph f ts (.var y)]
    have ext:∀ z∈Γ,z∈Δ:=fun z h=>List.mem_append_left _ h
    have qy := (graphConditionalEquality g f q law ts (.var y) (weaken guard ext)).mp dy
    exact (Relation.memCompileValue q ts R (.var y) qy).mpr ((Relation.memCompileValue f ts R (.var y) dy).mp (weaken d ext))
  · intro d
    apply withGraphValue f ts _ []
    intro y _ dy
    let Δ:=Γ++[graph f ts (.var y)]
    have ext:∀ z∈Γ,z∈Δ:=fun z h=>List.mem_append_left _ h
    have qy := (graphConditionalEquality g f q law ts (.var y) (weaken guard ext)).mp dy
    exact (Relation.memCompileValue f ts R (.var y) dy).mpr ((Relation.memCompileValue q ts R (.var y) qy).mp (weaken d ext))

theorem satConditionalEq {m : Nat} (S : Nat) (g f q a b : PR m) (ts : Fin m→Term)
    (guard:D T Γ (graph g ts (.num 1)))
    (law : ∀ (M : Type) [Ops M] [Model M],∀ xs : Fin m→M,eval g xs=O→eval f xs=eval q xs) :
    D T Γ ((satCode S f a b).compile ts) ↔ D T Γ ((satCode S q a b).compile ts) := by
  apply memConditionalEq S g (pair f (pair a b)) (pair q (pair a b)) ts guard
  intro M _ _ xs h
  simp only [pairE,law M xs h]

def subLeft : PR 5:=formLeft subP
def subRight : PR 5:=formRight subP
def subTermProg {m : Nat} (num : Bool) (x t p : PR m) := if num then two termSubLiteral (pair x t) p else p
def subSetProg {m : Nat} (num : Bool) (x t X : PR m) := if num then X else eqIf X x t X

theorem subTermProgModel {M : Type} [Ops M] [Model M] {m : Nat} (num : Bool) (x t p : PR m) (xs : Fin m→M) :
    eval (subTermProg num x t p) xs=subTermIf num (eval x xs) (eval t xs) (eval p xs) := by
  cases num <;> simp only [subTermProg,subTermIf,Bool.false_eq_true,ite_false,ite_true,twoE,pairE]; rfl

theorem subSetProgModel {M : Type} [Ops M] [Model M] {m : Nat} (num : Bool) (x t p : PR m) (xs : Fin m→M) :
    eval (subSetProg num x t p) xs=subSetIf num (eval x xs) (eval t xs) (eval p xs) := by
  cases num <;> simp only [subSetProg,subSetIf,Bool.false_eq_true,ite_false,ite_true,eqIfE']

theorem subResultModel {M : Type} [Ops M] [Model M] {m : Nat} (num : Bool) (p x t : PR m) (xs : Fin m→M) :
    eval (subResult num p x t) xs=subFormM num (eval x xs) (eval t xs) (eval p xs) := by
  rw [subResult,twoE,pairE];rfl

theorem subAProgModel {M : Type} [Ops M] [Model M] {m : Nat} (num : Bool) (x t a : PR m) (xs : Fin m→M) :
    eval (subAProg num x t a) xs=subUpdateA num (eval x xs) (eval t xs) (eval a xs) := by
  cases num <;> simp only [subAProg,subUpdateA,Bool.false_eq_true,ite_false,ite_true,L2Logic.Arithmetized.push,incE,pairE,termEvalPR,twoE]; rfl
theorem subBProgModel {M : Type} [Ops M] [Model M] {m : Nat} (num : Bool) (x t b : PR m) (xs : Fin m→M) :
    eval (subBProg num x t b) xs=subUpdateB num (eval x xs) (eval t xs) (eval b xs) := by
  cases num <;> simp only [subBProg,subUpdateB,Bool.false_eq_true,ite_false,ite_true,L2Logic.Arithmetized.push,incE,pairE,lookupPR,twoE]; rfl

theorem subCodeRead2 {M : Type} [Ops M] [Model M] (tag : Nat) (xs : Fin 5→M) (te:F (xs 4)=lit tag) :
    eval subP xs=eval (code2 tag subLeft subRight) xs := by
  simp only [subP,code2Model,subLeft,subRight,formLeft,formRight,formBody,oneE,Equations.proj]
  change xs 4=pairN (lit tag) (pairN (F (G (xs 4))) (G (G (xs 4))))
  rw [decodePair,←te,decodePair]

theorem subAtomicTruth {R S : Nat} (h:InstanceRules T Γ R S) (num : Bool) (tag : Nat) (ht:tag=0∨tag=1)
    (ts : Fin 5→Term) (ok:D T Γ (graph (subGuard num subP subX subT) ts (.num 1)))
    (te:D T Γ (graph (formTagTest subP tag) ts (.num 1))) :
    D T Γ ((satCode S (subResult num subP subX subT) subA subB).compile ts) ↔
      D T Γ ((satCode S subP (subAProg num subX subT subA) (subBProg num subX subT subB)).compile ts) := by
  let l:=subLeft;let r:=subRight
  let ls:=subTermProg num subX subT l;let rs:=subTermProg num subX subT r
  let a:=subAProg num subX subT subA;let b:=subBProg num subX subT subB
  let g:=subTagGuard num tag
  have gg:=subTagGuardProof num tag ts ok te
  have facts (M : Type) [Ops M] [Model M] (xs : Fin 5→M) (hh:eval g xs=O) :=
    subAtomModel num tag ht (xs 4) (xs 3) (xs 2) (xs 1) (subTagGuardRead num tag xs hh).1 (subTagGuardRead num tag xs hh).2
  have vL:D T Γ ((termValid l).compile ts):=by
    apply graphFromModelPredicateImp g _ ?_ ts gg
    intro M _ _ xs e
    apply (termValidModel _ _).mpr
    simp only [l,subLeft,formLeft,formBody,oneE,subP,Equations.proj]
    exact (facts M xs e).2.1
  have vR:D T Γ ((termValid r).compile ts):=by
    apply graphFromModelPredicateImp g _ ?_ ts gg
    intro M _ _ xs e
    apply (termValidModel _ _).mpr
    simp only [r,subRight,formRight,formBody,oneE,subP,Equations.proj]
    exact (facts M xs e).2.2.1
  have vLS:D T Γ ((termValid ls).compile ts):=by
    apply graphFromModelPredicateImp g _ ?_ ts gg
    intro M _ _ xs e
    apply (termValidModel _ _).mpr
    simp only [ls,subTermProgModel,l,subLeft,formLeft,formBody,oneE,subP,subX,subT,Equations.proj]
    exact (facts M xs e).2.2.2.1
  have vRS:D T Γ ((termValid rs).compile ts):=by
    apply graphFromModelPredicateImp g _ ?_ ts gg
    intro M _ _ xs e
    apply (termValidModel _ _).mpr
    simp only [rs,subTermProgModel,r,subRight,formRight,formBody,oneE,subP,subX,subT,Equations.proj]
    exact (facts M xs e).2.2.2.2.1
  have lc:=satConditionalEq S g (subResult num subP subX subT) (code2 tag ls rs) subA subB ts gg (by
    intro M _ _ xs e
    simp only [subResultModel,code2Model,ls,rs,subTermProgModel,l,r,subLeft,subRight,formLeft,formRight,formBody,oneE,subP,subX,subT,Equations.proj]
    exact (facts M xs e).1)
  have rc:=satConditionalEq S g subP (code2 tag l r) a b ts gg (fun M _ _ xs e=>subCodeRead2 tag xs (subTagGuardRead num tag xs e).2)
  have eq :=graphConditionalEquality g (atomTest tag subA ls rs) (atomTest tag a l r) ?_ ts (.num 1) gg
  · exact lc.trans ((computedAtomTruth h tag ht subA subB ls rs ts vLS vRS).trans
      (eq.trans ((computedAtomTruth h tag ht a b l r ts vL vR).symm.trans rc.symm)))
  · intro M _ _ xs e
    simp only [atomTestM,ls,rs,subTermProgModel,a,subAProgModel,l,r,subLeft,subRight,formLeft,formRight,formBody,oneE,subP,subX,subT,subA,Equations.proj]
    change (if (if tag=0 then termEvalM (xs 1) (subTermIf num (xs 3) (xs 2) (F (G (xs 4))))=termEvalM (xs 1) (subTermIf num (xs 3) (xs 2) (G (G (xs 4))))
      else termEvalM (xs 1) (subTermIf num (xs 3) (xs 2) (F (G (xs 4))))<ₚtermEvalM (xs 1) (subTermIf num (xs 3) (xs 2) (G (G (xs 4))))) then O else Z)=_
    rw [(facts M xs e).2.2.2.2.2.1,(facts M xs e).2.2.2.2.2.2]
    rfl

theorem subMembershipTruth {R S : Nat} (h:InstanceRules T Γ R S) (num : Bool) (ts : Fin 5→Term)
    (ok:D T Γ (graph (subGuard num subP subX subT) ts (.num 1)))
    (te:D T Γ (graph (formTagTest subP 2) ts (.num 1))) :
    D T Γ ((satCode S (subResult num subP subX subT) subA subB).compile ts) ↔
      D T Γ ((satCode S subP (subAProg num subX subT subA) (subBProg num subX subT subB)).compile ts) := by
  let l:=subLeft;let r:=subRight
  let ls:=subTermProg num subX subT l;let rs:=subSetProg num subX subT r
  let a:=subAProg num subX subT subA;let b:=subBProg num subX subT subB
  let g:=subTagGuard num 2
  have gg:=subTagGuardProof num 2 ts ok te
  have facts (M : Type) [Ops M] [Model M] (xs : Fin 5→M) (hh:eval g xs=O) :=
    subMemModel num (xs 4) (xs 3) (xs 2) (xs 1) (xs 0) (subTagGuardRead num 2 xs hh).1 (subTagGuardRead num 2 xs hh).2
  have vl:D T Γ ((termValid l).compile ts):=by
    apply graphFromModelPredicateImp g _ ?_ ts gg
    intro M _ _ xs e
    apply (termValidModel _ _).mpr
    simp only [l,subLeft,formLeft,formBody,oneE,subP,Equations.proj]
    exact (facts M xs e).2.1
  have vls:D T Γ ((termValid ls).compile ts):=by
    apply graphFromModelPredicateImp g _ ?_ ts gg
    intro M _ _ xs e
    apply (termValidModel _ _).mpr
    simp only [ls,subTermProgModel,l,subLeft,formLeft,formBody,oneE,subP,subX,subT,Equations.proj]
    exact (facts M xs e).2.2.1
  have lc:=satConditionalEq S g (subResult num subP subX subT) (code2 2 ls rs) subA subB ts gg (by
    intro M _ _ xs e
    simp only [subResultModel,code2Model,ls,rs,subTermProgModel,subSetProgModel,l,r,subLeft,subRight,formLeft,formRight,formBody,oneE,subP,subX,subT,Equations.proj]
    exact (facts M xs e).1)
  have rc:=satConditionalEq S g subP (code2 2 l r) a b ts gg (fun M _ _ xs e=>subCodeRead2 2 xs (subTagGuardRead num 2 xs e).2)
  have eq :=memConditionalEq R g (pair (lookupPR subB rs) (termEvalPR subA ls)) (pair (lookupPR b r) (termEvalPR a l)) ts gg (by
    intro M _ _ xs e
    simp only [pairE,lookupPR,termEvalPR,twoE,subB,subA,ls,rs,subTermProgModel,subSetProgModel,l,r,a,b,
      subAProgModel,subBProgModel,subLeft,subRight,formLeft,formRight,formBody,oneE,subP,subX,subT,Equations.proj]
    change pairN (lookupM (xs 0) (subSetIf num (xs 3) (xs 2) (G (G (xs 4)))))
      (termEvalM (xs 1) (subTermIf num (xs 3) (xs 2) (F (G (xs 4)))))=_
    rw [(facts M xs e).2.2.2.2,(facts M xs e).2.2.2.1]
    rfl)
  exact lc.trans ((computedMemTruth h subA subB ls rs ts vls).trans (eq.trans ((computedMemTruth h a b l r ts vl).symm.trans rc.symm)))

#print axioms subMembershipTruth
#print axioms subAtomicTruth
end L2Logic.CodedOmega.Literal.L2Transfer
