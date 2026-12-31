import PRAL2BridgeMathlib436.LiteralFormulaScopeChild

/-! Literal number/set-binder scope invariance. The same reply/bound
value updates both actual assignment codes before applying the smaller
formula induction hypothesis. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.CodedOmega.Literal.L2Transfer
open L2Logic.L2 L2Logic.ACA0.Context L2Logic.Arithmetized PALogic.Spec.PA PALogic.PAControls PALogic.PRRepresentation Aperture.Bridge Aperture.Code LogicCommon.Hilbert
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open scoped Aperture.PRA.Packed
open ModelArithmetic
variable {T : L2.Form→Prop} {Γ : List L2.Form}
local notation "push" => L2Logic.Arithmetized.push

theorem evalComposeInputs {M : Type} [Ops M] [Model M] {k m : Nat} (f : PR k) (gs : Fin k→PR m) (xs : Fin m→M) :
    eval (composeInputs f gs) xs=eval f (fun i=>eval (gs i) xs) := by
  induction f with
  | zero => rw [composeInputs,Equations.zero,Equations.zero]
  | proj i => rw [composeInputs,Equations.proj]
  | succ => rw [composeInputs,Equations.comp]
  | recN b s _ _ => rw [composeInputs,Equations.comp]
  | comp f fs _ ih =>
    rw [composeInputs,Equations.comp,Equations.comp]
    congr 1
    funext i
    exact ih i gs

theorem evalShifted {M : Type} [Ops M] [Model M] {k : Nat} (p : PR k) (xs : Fin (k+1)→M) :
    eval (shifted p) xs=eval p (fun i=>xs i.succ) := by
  rw [shifted,evalComposeInputs]
  congr 1
  funext i
  exact Equations.proj _ _

theorem scopeAllValid (tag : Nat) (ht:tag=5∨tag=6) (ts : Fin 5→Term)
    (ok:D T Γ (graph scopeMain ts (.num 1))) (te:D T Γ (graph (formTagTest scopeP tag) ts (.num 1))) :
    D T Γ ((formValid scopeRight).compile ts) := by
  apply graphFromModelPredicateImp2 _ _ _ ?_ ts ok te
  intro M _ _ xs hh htag
  apply (formValidModel _ _).mpr
  rw [scopeRight,formRight,formBody,oneE,oneE,scopeP,Equations.proj]
  have s:=scopeMainRead xs hh
  have t:=scopeTagRead tag xs htag
  have eq:xs 4=codeTwoM tag (F (G (xs 4))) (G (G (xs 4))):=by unfold codeTwoM;rw [decodePair,←t,decodePair]
  exact (formAllValid tag ht _ _).mp (eq ▸ s.1)

theorem scopeAllChildGuard (tag : Nat) (ht:tag=5∨tag=6) (ts : Fin 6→Term)
    (ok:D T Γ (graph (shifted scopeMain) ts (.num 1)))
    (te:D T Γ (graph (shifted (formTagTest scopeP tag)) ts (.num 1))) :
    D T Γ (graph (scopeGuard (shifted scopeRight)
      (quantA tag scopeA scopeLeft) (quantB tag scopeB scopeLeft)
      (quantA tag scopeC scopeLeft) (quantB tag scopeD scopeLeft)) ts (.num 1)) := by
  apply graphFromModelPredicateImp2 _ _ _ ?_ ts ok te
  intro M _ _ xs hh htag
  rw [evalShifted] at hh htag
  have s:=scopeMainRead (fun i=>xs i.succ) hh
  have t:=scopeTagRead tag (fun i=>xs i.succ) htag
  apply (scopeGuardIff _ _ _ _ _ xs).mpr
  rcases ht with rfl|rfl
  · simp only [quantA,quantB,ite_true,show (5:Nat)≠6 from by decide,ite_false,evalShifted,
      L2Logic.Arithmetized.push,incE,pairE,scopeRight,formRight,formBody,scopeLeft,formLeft,oneE,scopeP,
      scopeA,scopeB,scopeC,scopeD,Equations.proj]
    exact scopeAllNumber _ _ _ _ _ (xs 0) s t
  · simp only [quantA,quantB,ite_true,show (6:Nat)≠5 from by decide,ite_false,evalShifted,
      L2Logic.Arithmetized.push,incE,pairE,scopeRight,formRight,formBody,scopeLeft,formLeft,oneE,scopeP,
      scopeA,scopeB,scopeC,scopeD,Equations.proj]
    exact scopeAllSet _ _ _ _ _ (xs 0) s t

theorem scopeAllChildLess (tag : Nat) (ht:tag=5∨tag=6) :
    ∀ (M : Type) [Ops M] [Model M],∀ xs : Fin 6→M,
      eval (shifted (formTagTest scopeP tag)) xs=O → eval (shifted scopeRight) xs<ₚeval (shifted scopeP) xs := by
  intro M _ _ xs h
  rw [evalShifted] at h
  have t:=scopeTagRead tag (fun i=>xs i.succ) h
  change F (xs 5)=lit tag at t
  simp only [evalShifted,scopeRight,formRight,formBody,oneE,scopeP,Equations.proj]
  change G (G (xs 5))<ₚxs 5
  have eq:xs 5=codeTwoM tag (F (G (xs 5))) (G (G (xs 5))):=by unfold codeTwoM;rw [decodePair,←t,decodePair]
  conv_rhs=>rw [eq]
  exact codeTwoRightSmall tag (by omega) _ _

theorem scopeQuantChildCore (S x y : Nat) (xy:x≠y) (tag : Nat) (ht:tag=5∨tag=6)
    (pref : D T Γ (indPrefix x y ((scopePredicate S).compile (scopeOne (.var x)))))
    (a b c d v : Term)
    (ok:D T Γ (graph scopeMain (scopeArgs (.var y) a b c d) (.num 1)))
    (te:D T Γ (graph (formTagTest scopeP tag) (scopeArgs (.var y) a b c d) (.num 1))) :
    D T Γ ((satCode S (shifted scopeRight) (quantA tag scopeA scopeLeft) (quantB tag scopeB scopeLeft)).compile (Fin.cases v (scopeArgs (.var y) a b c d))) ↔
      D T Γ ((satCode S (shifted scopeRight) (quantA tag scopeC scopeLeft) (quantB tag scopeD scopeLeft)).compile (Fin.cases v (scopeArgs (.var y) a b c d))) := by
  let base:=scopeArgs (.var y) a b c d
  let ts : Fin 6→Term:=Fin.cases v base
  have ok' : D T Γ (graph (shifted scopeMain) ts (.num 1)) := (shiftedGraph scopeMain base v (.num 1)).mpr ok
  have te' : D T Γ (graph (shifted (formTagTest scopeP tag)) ts (.num 1)) := (shiftedGraph (formTagTest scopeP tag) base v (.num 1)).mpr te
  have pv : D T Γ (graph (shifted scopeP) ts (.var y)):=(shiftedGraph scopeP base v (.var y)).mpr (eqRefl _)
  have gc := scopeAllChildGuard tag ht ts ok' te'
  exact scopeChildFromPrefix (T:=T) (Γ:=Γ) S x y xy pref (shifted scopeRight)
    (quantA tag scopeA scopeLeft) (quantB tag scopeB scopeLeft)
    (quantA tag scopeC scopeLeft) (quantB tag scopeD scopeLeft) (shifted scopeP)
    ts pv (shifted (formTagTest scopeP tag)) te' (scopeAllChildLess tag ht) gc

theorem scopeQuantChildIff (S x y : Nat) (xy:x≠y) (tag : Nat) (ht:tag=5∨tag=6)
    (pref : D T Γ (indPrefix x y ((scopePredicate S).compile (scopeOne (.var x)))))
    (a b c d v : Term)
    (ok:D T Γ (graph scopeMain (scopeArgs (.var y) a b c d) (.num 1)))
    (te:D T Γ (graph (formTagTest scopeP tag) (scopeArgs (.var y) a b c d) (.num 1))) :
    D T Γ ((quantBody S tag scopeA scopeB scopeLeft scopeRight).compile (Fin.cases v (scopeArgs (.var y) a b c d))) ↔
      D T Γ ((quantBody S tag scopeC scopeD scopeLeft scopeRight).compile (Fin.cases v (scopeArgs (.var y) a b c d))) :=
  scopeQuantChildCore S x y xy tag ht pref a b c d v ok te

theorem scopeAllTruth {R S : Nat} (h:InstanceRules T Γ R S) (x y : Nat) (xy:x≠y) (tag : Nat) (ht:tag=5∨tag=6)
    (pref : D T Γ (indPrefix x y ((scopePredicate S).compile (scopeOne (.var x)))))
    (a b c d : Term)
    (ok:D T Γ (graph scopeMain (scopeArgs (.var y) a b c d) (.num 1)))
    (te:D T Γ (graph (formTagTest scopeP tag) (scopeArgs (.var y) a b c d) (.num 1))) :
    D T Γ (satAt S (.var y) a b) ↔ D T Γ (satAt S (.var y) c d) := by
  let ts:=scopeArgs (.var y) a b c d
  have valid:=scopeAllValid tag ht ts ok te
  have cv:=scopeCode2Value tag (.var y) a b c d te
  have l:=satValue S (code2 tag scopeLeft scopeRight) scopeA scopeB ts (.var y) a b cv (eqRefl _) (eqRefl _)
  have r:=satValue S (code2 tag scopeLeft scopeRight) scopeC scopeD ts (.var y) c d cv (eqRefl _) (eqRefl _)
  have ll:=computedQuantTruth h tag ht scopeA scopeB scopeLeft scopeRight ts valid
  have rr:=computedQuantTruth h tag ht scopeC scopeD scopeLeft scopeRight ts valid
  constructor
  · intro q
    apply r.mp
    apply rr.mpr
    have q':=ll.mp (l.mpr q)
    apply Relation.allCompileIntroFresh (quantBody S tag scopeC scopeD scopeLeft scopeRight) ts []
    intro v _ _ _
    exact (scopeQuantChildIff S x y xy tag ht pref a b c d (.var v) ok te).mp
      (Relation.allCompileElim (quantBody S tag scopeA scopeB scopeLeft scopeRight) ts (.var v) q')
  · intro q
    apply l.mp
    apply ll.mpr
    have q':=rr.mp (r.mpr q)
    apply Relation.allCompileIntroFresh (quantBody S tag scopeA scopeB scopeLeft scopeRight) ts []
    intro v _ _ _
    exact (scopeQuantChildIff S x y xy tag ht pref a b c d (.var v) ok te).mpr
      (Relation.allCompileElim (quantBody S tag scopeC scopeD scopeLeft scopeRight) ts (.var v) q')

#print axioms scopeQuantChildIff
#print axioms scopeAllTruth
end L2Logic.CodedOmega.Literal.L2Transfer
