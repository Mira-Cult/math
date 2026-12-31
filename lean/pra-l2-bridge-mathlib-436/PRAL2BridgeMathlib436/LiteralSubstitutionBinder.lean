import PRAL2BridgeMathlib436.LiteralSubstitutionBinderLocal

/-! Literal semantic substitution through the actual quantified raw
formula code. Assignment shadowing/commutation uses the independently
proved scope theorem, and recursive substitution uses only strict
smaller-formula hypotheses. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.CodedOmega.Literal.L2Transfer
open L2Logic.L2 L2Logic.ACA0.Context L2Logic.Arithmetized PALogic.Spec.PA PALogic.PAControls PALogic.PRRepresentation Aperture.Bridge Aperture.Code LogicCommon.Hilbert
open Aperture.PRA Aperture.PRA.Packed
open scoped Aperture.PRA.Packed
open ModelArithmetic
variable {T : L2.Form→Prop} {Γ : List L2.Form}

theorem shiftedSubResult {m : Nat} (num : Bool) (p x t : PR m) :
    shifted (subResult num p x t)=subResult num (shifted p) (shifted x) (shifted t) := by
  simp only [shifted,subResult,composeInputTwo,composeInputPair]

theorem subBinderValid (num : Bool) (tag : Nat) (ht:tag=5∨tag=6) (shadow : Bool) (ts : Fin 5→Term)
    (g:D T Γ (graph (binderSubGuard num tag shadow) ts (.num 1))) :
    D T Γ ((formValid subRight).compile ts) ∧ D T Γ ((formValid (binderSubBody num shadow)).compile ts) := by
  constructor
  · apply graphFromModelPredicateImp _ _ ?_ ts g
    intro M _ _ xs hh
    obtain ⟨hs,te,_⟩:=binderSubGuardRead num tag shadow xs hh
    have eq:xs 4=codeTwoM tag (F (G (xs 4))) (G (G (xs 4))):=by unfold codeTwoM;rw [decodePair,←te,decodePair]
    apply (formValidModel _ _).mpr
    simp only [subRight,formRight,formBody,oneE,subP,Equations.proj]
    exact (formAllValid tag ht _ _).mp (eq ▸ hs.1)
  · apply graphFromModelPredicateImp _ _ ?_ ts g
    intro M _ _ xs hh
    obtain ⟨hs,te,_⟩:=binderSubGuardRead num tag shadow xs hh
    have eq:xs 4=codeTwoM tag (F (G (xs 4))) (G (G (xs 4))):=by unfold codeTwoM;rw [decodePair,←te,decodePair]
    have vp:formHeightM (G (G (xs 4)))≠Z:=(formAllValid tag ht _ _).mp (eq ▸ hs.1)
    apply (formValidModel _ _).mpr
    cases shadow
    · simp only [binderSubBody,Bool.false_eq_true,ite_false,subResultModel,subRight,formRight,formBody,oneE,subP,subX,subT,Equations.proj]
      exact subFormulaValid num _ _ _ vp hs.2.1
    · simp only [binderSubBody,ite_true,subRight,formRight,formBody,oneE,subP,Equations.proj]
      exact vp

theorem subBinderChildIff {R S : Nat} (h:InstanceRules T Γ R S) (num : Bool) (tag : Nat) (ht:tag=5∨tag=6) (shadow : Bool)
    (X Y : Nat) (xy:X≠Y) (pref:D T Γ (indPrefix X Y ((subPredicate S num).compile (scopeOne (.var X)))))
    (x t a b v : Term) (g:D T Γ (graph (binderSubGuard num tag shadow) (subArgs (.var Y) x t a b) (.num 1))) :
    D T Γ ((satCode S (shifted (binderSubBody num shadow)) (bindA tag) (bindB tag)).compile (Fin.cases v (subArgs (.var Y) x t a b))) ↔
      D T Γ ((satCode S (shifted subRight) (targetA num tag) (targetB num tag)).compile (Fin.cases v (subArgs (.var Y) x t a b))) := by
  let base:=subArgs (.var Y) x t a b
  let ts : Fin 6→Term:=Fin.cases v base
  let p:=shifted subRight
  let x':=shifted subX
  let t':=shifted subT
  cases shadow
  · have g':D T Γ (graph (shifted (binderSubGuard num tag false)) ts (.num 1)):=(shiftedGraph (binderSubGuard num tag false) base v (.num 1)).mpr g
    have pv:D T Γ (graph (shifted subP) ts (.var Y)):=(shiftedGraph subP base v (.var Y)).mpr (eqRefl _)
    have ok:=binderChildGuard num tag ht ts g'
    have sc:=binderScopeGuard num tag ht false ts g'
    have c1:=subChildFromPrefix (T:=T) (Γ:=Γ) S num X Y xy pref p x' t' (bindA tag) (bindB tag) (shifted subP) ts pv
      (shifted (binderSubGuard num tag false)) g' (binderChildLess num tag ht) ok
    have c2:=computedScopeIff (T:=T) (Γ:=Γ) h p (sourceA num tag false) (sourceB num tag false) (targetA num tag) (targetB num tag) ts sc
    change D T Γ ((satCode S (shifted (subResult num subRight subX subT)) (bindA tag) (bindB tag)).compile ts) ↔ _
    rw [shiftedSubResult]
    exact c1.trans c2
  · have g':D T Γ (graph (shifted (binderSubGuard num tag true)) ts (.num 1)):=(shiftedGraph (binderSubGuard num tag true) base v (.num 1)).mpr g
    have sc:=binderScopeGuard num tag ht true ts g'
    exact computedScopeIff h p (sourceA num tag true) (sourceB num tag true) (targetA num tag) (targetB num tag) ts sc

theorem subBinderTruth {R S : Nat} (h:InstanceRules T Γ R S) (num : Bool) (tag : Nat) (ht:tag=5∨tag=6) (shadow : Bool)
    (X Y : Nat) (xy:X≠Y) (pref:D T Γ (indPrefix X Y ((subPredicate S num).compile (scopeOne (.var X)))))
    (x t a b : Term) (g:D T Γ (graph (binderSubGuard num tag shadow) (subArgs (.var Y) x t a b) (.num 1))) :
    D T Γ ((satCode S (subResult num subP subX subT) subA subB).compile (subArgs (.var Y) x t a b)) ↔
      D T Γ ((satCode S subP (subAProg num subX subT subA) (subBProg num subX subT subB)).compile (subArgs (.var Y) x t a b)) := by
  let ts:=subArgs (.var Y) x t a b
  let gg:=binderSubGuard num tag shadow
  let p:=subRight;let q:=binderSubBody num shadow
  let a':=subAProg num subX subT subA;let b':=subBProg num subX subT subB
  obtain ⟨vp,vq⟩:=subBinderValid num tag ht shadow ts g
  have l:=satConditionalEq S gg (subResult num subP subX subT) (code2 tag subLeft q) subA subB ts g
    (fun _ _ _ xs=>subBinderBodyCodeModel num tag ht shadow xs)
  have r:=satConditionalEq S gg subP (code2 tag subLeft p) a' b' ts g
    (fun _ _ _ xs e=>subCodeRead2 tag xs (binderSubGuardRead num tag shadow xs e).2.1)
  have ll:=computedQuantTruth h tag ht subA subB subLeft q ts vq
  have rr:=computedQuantTruth h tag ht a' b' subLeft p ts vp
  constructor
  · intro input
    apply r.mpr
    apply rr.mpr
    have inp:=ll.mp (l.mp input)
    apply Relation.allCompileIntroFresh (quantBody S tag a' b' subLeft p) ts []
    intro v _ _ _
    exact (subBinderChildIff (T:=T) (Γ:=Γ) h num tag ht shadow X Y xy pref x t a b (.var v) g).mp
      (Relation.allCompileElim (quantBody S tag subA subB subLeft q) ts (.var v) inp)
  · intro input
    apply l.mpr
    apply ll.mpr
    have inp:=rr.mp (r.mp input)
    apply Relation.allCompileIntroFresh (quantBody S tag subA subB subLeft q) ts []
    intro v _ _ _
    exact (subBinderChildIff (T:=T) (Γ:=Γ) h num tag ht shadow X Y xy pref x t a b (.var v) g).mpr
      (Relation.allCompileElim (quantBody S tag a' b' subLeft p) ts (.var v) inp)

#print axioms subBinderChildIff
#print axioms subBinderTruth
end L2Logic.CodedOmega.Literal.L2Transfer
