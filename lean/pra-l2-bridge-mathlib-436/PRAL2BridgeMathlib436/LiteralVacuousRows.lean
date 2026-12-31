import PRAL2BridgeMathlib436.LiteralFormulaScopeComputed

/-! Literal truth of the original numeric and set vacuous-quantifier
axiom rows, discharged by the internal scope theorem. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.CodedOmega.Literal.L2Transfer
open L2Logic.L2 L2Logic.ACA0.Context L2Logic.Arithmetized PALogic.Spec.PA PALogic.PRRepresentation Aperture.Bridge Aperture.Code LogicCommon.Hilbert
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open scoped Aperture.PRA.Packed
open ModelArithmetic
variable {T : L2.Form→Prop} {Γ : List L2.Form}
attribute [local instance] Classical.propDecidable

def vacuousTest {m : Nat} (num : Bool) (x p : PR m) := boolNot (two (freePR num) x p)

theorem vacuousTestIff {M : Type} [Ops M] [Model M] {m : Nat} (num : Bool) (x p : PR m) (xs : Fin m→M) :
    eval (vacuousTest num x p) xs=O ↔ freeM num (eval x xs) (eval p xs)=Z := by
  rw [vacuousTest,boolNot,chooseE,twoE,constE,Equations.zero,condModel]
  change (if freeM num (eval x xs) (eval p xs)=Z then O else Z)=O ↔ _
  by_cases h:freeM num (eval x xs) (eval p xs)=Z <;> simp [h,O]; exact fun h=>Equations.nz Z h.symm

theorem vacuousScopeGuard {m : Nat} (num : Bool) (tag : Nat) (ht:if num then tag=5 else tag=6)
    (a b x p : PR m) (ts : Fin (m+1)→Term)
    (valid:D T Γ (graph (shifted (formValidProgram p)) ts (.num 1)))
    (vf:D T Γ (graph (shifted (vacuousTest num x p)) ts (.num 1))) :
    D T Γ (graph (scopeGuard (shifted p) (shifted a) (shifted b) (quantA tag a x) (quantB tag b x)) ts (.num 1)) := by
  apply graphFromModelPredicateImp2 _ _ _ ?_ ts valid vf
  intro M _ _ xs ha hb
  rw [evalShifted] at ha hb
  let vals:=fun i:Fin m=>xs i.succ
  have good:formHeightM (eval p vals)≠Z:=(formValidModel p vals).mp ha
  have free:freeM num (eval x vals) (eval p vals)=Z:=(vacuousTestIff num x p vals).mp hb
  apply (scopeGuardIff _ _ _ _ _ xs).mpr
  cases num
  · have eq:tag=6:=ht
    subst tag
    simp only [quantA,quantB,show (6:Nat)≠5 from by decide,ite_false,ite_true,evalShifted,L2Logic.Arithmetized.push,incE,pairE,Equations.proj]
    exact ⟨good,fun _ _ _=>rfl,agreePushNonfree false _ _ _ _ free⟩
  · have eq:tag=5:=ht
    subst tag
    simp only [quantA,quantB,show (5:Nat)≠6 from by decide,ite_false,ite_true,evalShifted,L2Logic.Arithmetized.push,incE,pairE,Equations.proj]
    exact ⟨good,agreePushNonfree true _ _ _ _ free,fun _ _ _=>rfl⟩

theorem computedVacuous {m : Nat} {R S : Nat} (h:InstanceRules T Γ R S) (num : Bool) (tag : Nat)
    (ht:if num then tag=5 else tag=6) (a b x p : PR m) (ts : Fin m→Term)
    (valid:D T Γ ((formValid p).compile ts)) (vf:D T Γ (graph (vacuousTest num x p) ts (.num 1))) :
    D T Γ ((satCode S (code2 3 p (code2 tag x p)) a b).compile ts) := by
  have tags:tag=5∨tag=6:=by cases num;exact Or.inr ht;exact Or.inl ht
  apply computedImpIntro h p (code2 tag x p) a b ts valid (modelFormAllValid tag tags x p ts valid)
  apply introImp
  let Δ:=Γ++[(satCode S p a b).compile ts]
  have E : ∀ f∈Γ,f∈Δ:=fun f hf=>List.mem_append_left _ hf
  have vv:=weaken valid E
  apply (computedQuantTruth (h.weaken E) tag tags a b x p ts vv).mpr
  apply Relation.allCompileIntroFresh (quantBody S tag a b x p) ts []
  intro v _ _ _
  let us : Fin (m+1)→Term:=Fin.cases (.var v) ts
  have valid' : D T Δ (graph (shifted (formValidProgram p)) us (.num 1)):=(shiftedGraph (formValidProgram p) ts (.var v) (.num 1)).mpr vv
  have free' : D T Δ (graph (shifted (vacuousTest num x p)) us (.num 1)):=(shiftedGraph (vacuousTest num x p) ts (.var v) (.num 1)).mpr (weaken vf E)
  have good:=vacuousScopeGuard num tag ht a b x p us valid' free'
  have input : D T Δ ((satCode S p a b).compile ts):=hyp (List.mem_append_right _ (List.mem_singleton_self _))
  have input' := (computedSatShift S p a b ts (.var v)).mpr input
  exact (computedScopeIff (h.weaken E) (shifted p) (shifted a) (shifted b) (quantA tag a x) (quantB tag b x) us good).mp input'

def vacRowGuard (num : Bool) : PR 1 := vacuousTest num (rowArg 0) (rowArg 1)
def vacCode {m : Nat} (tag : Nat) (x p : PR m) := code2 3 p (code2 tag x p)
def vacRowResult (tag : Nat) : PR 1 := vacCode tag (rowArg 0) (rowArg 1)

theorem vacRowGuardModel {M : Type} [Ops M] [Model M] (num : Bool) (xs : Fin 4→M) :
    eval (lift2 (axInputGuard (vacRowGuard num))) xs=O→
      eval (vacuousTest num (lift2 (axArg 0)) (lift2 (axArg 1))) xs=O := by
  intro h
  rw [lift2M,at2,axInputGuard,nonzeroPRModel,oneE,at1,vacRowGuard,vacuousTest,boolNot,chooseE,twoE,constE,Equations.zero,condModel,rowArg,rowArg,listArgM,listArgM,Equations.proj] at h
  apply (vacuousTestIff num _ _ _).mpr
  rw [lift2M,lift2M,at2,at2,axArg,axArg,listArgM,listArgM]
  change at2 (freePR num) (slot (lit 0) (eval axInput (Aperture.PRA.push (xs 0) (Aperture.PRA.push (xs 1) Fin.elim0)))) (slot (lit 1) (eval axInput (Aperture.PRA.push (xs 0) (Aperture.PRA.push (xs 1) Fin.elim0))))=Z
  let z:=eval axInput (Aperture.PRA.push (xs 0) (Aperture.PRA.push (xs 1) Fin.elim0))
  change at2 (freePR num) (slot (lit 0) z) (slot (lit 1) z)=Z
  by_contra no
  have no' : at2 (freePR num) (slot (lit 0) (Aperture.PRA.push (eval axInput (Aperture.PRA.push (xs 0) (Aperture.PRA.push (xs 1) Fin.elim0))) Fin.elim0 0)) (slot (lit 1) (Aperture.PRA.push (eval axInput (Aperture.PRA.push (xs 0) (Aperture.PRA.push (xs 1) Fin.elim0))) Fin.elim0 0))≠Z := no
  rw [ite_eq_right no',ite_eq_left rfl] at h
  exact Equations.nz Z h.symm

theorem vacRowResultModel {M : Type} [Ops M] [Model M] (tag : Nat) (xs : Fin 4→M) :
    eval (lift2 (one (vacRowResult tag) axInput)) xs=eval (vacCode tag (lift2 (axArg 0)) (lift2 (axArg 1))) xs := by
  simp only [lift2M,at2,oneE,at1,vacRowResult,vacCode,code2,pairE,constE,rowArg,listArgM,Equations.proj,axArg]
  rfl

theorem vacRowTruth {R S : Nat} (h:InstanceRules T Γ R S) (i : Fin literalRows.length)
    (num : Bool) (tagQ : Nat) (ht:if num then tagQ=5 else tagQ=6)
    (row:literalRows[i]=rowPR 2 [heightArg 1] (vacRowGuard num) (vacRowResult tagQ))
    (e n a b c : Term) (ok:D T Γ (graph axChecked (args2 e n) (.num 1)))
    (tag:D T Γ (graph (axTag i.val) (args2 e n) (.num 1))) (dc:D T Γ (graph bodyConclusion (args2 e n) c)) :
    D T Γ (satAt S c a b) := by
  have facts:=axRowFacts i 2 [heightArg 1] (vacRowGuard num) (vacRowResult tagQ) row (args2 e n) ok tag
  have vp:=axArgValidLift 1 e n a b (facts.heights _ (by simp))
  have g0: D T Γ (graph (lift2 (axInputGuard (vacRowGuard num))) (terms4 e n a b) (.num 1)):=
    (lift2Value _ e n a b _).mpr facts.guardValid
  have vf:=graphFromModelPredicateImp _ _ (fun _ _ _ xs=>vacRowGuardModel num xs) (terms4 e n a b) g0
  have d:=computedVacuous h num tagQ ht (.proj 2) (.proj 3) (lift2 (axArg 0)) (lift2 (axArg 1)) (terms4 e n a b) vp vf
  have g:=schemaCodeReadback (vacRowResult tagQ) _ e n a b c (fun _ _ _ xs=>vacRowResultModel tagQ xs) dc facts.conclusionMatches
  exact (satValue S _ (.proj 2) (.proj 3) (terms4 e n a b) c a b g (eqRefl _) (eqRefl _)).mp d

theorem row4Truth {R S : Nat} (h:InstanceRules T Γ R S) (e n a b c : Term)
    (ok:D T Γ (graph axChecked (args2 e n) (.num 1))) (tag:D T Γ (graph (axTag 4) (args2 e n) (.num 1)))
    (dc:D T Γ (graph bodyConclusion (args2 e n) c)) : D T Γ (satAt S c a b) :=
  vacRowTruth h ⟨4,by decide⟩ true 5 rfl rfl e n a b c ok tag dc

theorem row7Truth {R S : Nat} (h:InstanceRules T Γ R S) (e n a b c : Term)
    (ok:D T Γ (graph axChecked (args2 e n) (.num 1))) (tag:D T Γ (graph (axTag 7) (args2 e n) (.num 1)))
    (dc:D T Γ (graph bodyConclusion (args2 e n) c)) : D T Γ (satAt S c a b) :=
  vacRowTruth h ⟨7,by decide⟩ false 6 rfl rfl e n a b c ok tag dc

#print axioms row4Truth
#print axioms row7Truth
end L2Logic.CodedOmega.Literal.L2Transfer
