import OrdinalAnalysisAdaptersBuchholzPi11436.TemplateParity
import OrdinalAnalysisAdaptersBuchholzPi11436.RowLeaves
import ParameterFreeReadersCoding.BuchholzTIFormulas
import OrdinalAnalysisAdaptersBuchholzPi11436.FiniteCutTransfer

/-! Independent indexed semantics of the actual fixed-cut target formula.
The final statement uses only the core legality/comparison atoms and
one external subset variable. -/
set_option autoImplicit false
namespace ParameterFreeReaders.ObjectID.Named
open L2Logic.L2 L2Logic.Indexed
open PALogic.Spec.PA (Env)
open Aperture.Bridge Aperture.Code

def Core : Formula→Prop
  | .atom 0 [_] => True
  | .atom 3 [_,_] => True
  | .atom (_i+4) [_] => True
  | .atom _ _ => False
  | .bot => True
  | .imp p q => Core p ∧ Core q
  | .all p => Core p

def sourceEnv (e : E) (a : Env) : Nat→Nat :=
  fun i=>(atArg (.var i) e).eval a

def sourceSets {U : Type} (M : U→Nat→Prop) (s : IndexEnv U) : Nat→Buchholz.Term→Prop :=
  fun j v=>M (s (j+1)) (Buchholz.code v)

private theorem argumentEval (e : E) (a : Env) (t : Argument) :
    (atArg t e).eval a=t.denote (sourceEnv e a) := by
  cases t with
  | var i => rfl
  | lit n => exact PALogic.PATrace.eval_num _ _

attribute [local irreducible] PALogic.PRRepresentation.compile Buchholz.comparePR Buchholz.legalPR

private theorem atomLegalParity {U : Type} (M : U→Nat→Prop) (s : IndexEnv U)
    (other : PR 2) (e : E) (ge : good e) (a : Env) (t : Argument) :
    (atomFormula other 0 [atArg t e]).holdsIndexed M a s ↔
      Holds (arithmeticModel (sourceSets M s)) (sourceEnv e a) (legalAtom t) := by
  have gt : good [atArg t e] := by
    intro u hu
    have h : u=atArg t e := by simpa using hu
    subst u
    exact atArgGood e ge t
  rw [atomTemplateHolds M s _ _ _ gt]
  rw [holdsLegal]
  change (L2Logic.L2.ofPA (PALogic.PRRepresentation.compile Buchholz.legalPR
    (fun _=>.var 0) (.num 1))).holdsIndexed M (inputEnv [atArg t e] a) s ↔ _
  rw [L2Logic.Arithmetized.Relation.ofPA_indexed,PALogic.PRRepresentation.compileCorrect]
  rw [PALogic.PATrace.eval_num]
  have eq : (fun _ : Fin 1=> (inputEnv [atArg t e] a) 0)=cons (t.denote (sourceEnv e a)) Fin.elim0 := by
    funext j
    refine Fin.cases ?_ (fun j=>Fin.elim0 j) j
    exact argumentEval e a t
  change Buchholz.legalPR.eval (fun _ : Fin 1=> inputEnv [atArg t e] a 0)=1 ↔ _
  rw [eq]
  exact Buchholz.legalPRExact _

private theorem atomOrderParity {U : Type} (M : U→Nat→Prop) (s : IndexEnv U)
    (other : PR 2) (e : E) (ge : good e) (a : Env) (t u : Argument) :
    (atomFormula other 3 [atArg t e,atArg u e]).holdsIndexed M a s ↔
      Holds (arithmeticModel (sourceSets M s)) (sourceEnv e a) (ltAtom t u) := by
  have gt : good [atArg t e,atArg u e] := by
    intro w hw
    simp at hw
    rcases hw with rfl|rfl
    · exact atArgGood e ge _
    · exact atArgGood e ge _
  rw [atomTemplateHolds M s _ _ _ gt,holdsLT]
  change (L2Logic.L2.ofPA (PALogic.PRRepresentation.compile Buchholz.comparePR
    (fun j=>.var j.val) (.num 1))).holdsIndexed M (inputEnv [atArg t e,atArg u e] a) s ↔ _
  rw [L2Logic.Arithmetized.Relation.ofPA_indexed,PALogic.PRRepresentation.compileCorrect]
  rw [PALogic.PATrace.eval_num]
  have eq : (fun j : Fin 2 => inputEnv [atArg t e,atArg u e] a j.val)=
      cons (t.denote (sourceEnv e a)) (cons (u.denote (sourceEnv e a)) Fin.elim0) := by
    funext j
    refine Fin.cases ?_ (fun j=>Fin.cases ?_ (fun j=>Fin.elim0 j) j) j
    · exact argumentEval e a t
    · exact argumentEval e a u
  change Buchholz.comparePR.eval (fun j : Fin 2=> inputEnv [atArg t e,atArg u e] a j.val)=1 ↔ _
  rw [eq]
  change test Buchholz.comparePR _ _=1 ↔ _
  rw [Buchholz.comparePRExact]
  unfold Buchholz.beforeCode
  rw [← Buchholz.before_iff]
  cases Buchholz.before _ _ <;> simp

private theorem atomRowParity {U : Type} (M : U→Nat→Prop) (s : IndexEnv U)
    (other : PR 2) (e : E) (a : Env) (i : Nat) (t : Argument) :
    (atomFormula other (rowSymbol i) [atArg t e]).holdsIndexed M a s ↔
      Holds (arithmeticModel (sourceSets M s)) (sourceEnv e a) (rowAtom i t) := by
  rw [holdsRow]
  unfold sourceSets
  rw [Buchholz.code_uncode]
  change M (s (i+1)) ((atArg t e).eval a) ↔ _
  rw [argumentEval]

private theorem argNames (e : E) (i : Nat) :
    ∀ x∈(atArg (.var i) e).vars,x∈names e := by
  intro x hx
  unfold atArg at hx
  cases h:e[i]? with
  | none => simp [h,PALogic.Spec.PA.Term.vars] at hx
  | some t => exact List.mem_flatMap.mpr ⟨t,List.mem_of_getElem? h,by simpa [h] using hx⟩

theorem sourceEnvExtend (e : E) (a : Env) (x n : Nat) (fresh : x∉names e) :
    sourceEnv (.var x::e) (a.update x n)=extend n (sourceEnv e a) := by
  funext j
  cases j with
  | zero => simp [sourceEnv,atArg,extend,PALogic.Spec.PA.Term.eval,PALogic.Spec.PA.Env.update]
  | succ j =>
    change (atArg (.var j) e).eval (a.update x n)=(atArg (.var j) e).eval a
    exact PALogic.PATrace.eval_update_of_not_mem _ _ _ _ (fun h=>fresh (argNames e j x h))

theorem Tr.coreHolds {U : Type} (M : U→Nat→Prop) (s : IndexEnv U)
    {other : PR 2} {e p P} (h : Tr (buchholzAtoms other) e p P)
    (ge : good e) (hc : Core p) (a : Env) :
    P.holdsIndexed M a s ↔ Holds (arithmeticModel (sourceSets M s)) (sourceEnv e a) p := by
  induction h generalizing a with
  | @atom e i xs =>
    unfold Core at hc
    split at hc
    all_goals try contradiction
    all_goals simp_all only [Formula.atom.injEq]
    · exact atomLegalParity M s other e ge a _
    · exact atomOrderParity M s other e ge a _ _
    · exact atomRowParity M s other e a _ _
  | bot => simp [Form.holdsIndexed,Holds,PALogic.Spec.PA.Term.eval]
  | imp hp hq ih jh => simp [Form.holdsIndexed,Holds,ih ge hc.1,jh ge hc.2]
  | @all e p P x he hf h ih =>
    simp only [Form.holdsIndexed,Holds]
    apply forall_congr' fun n=>?_
    rw [ih (goodConsVar ge he) hc,sourceEnvExtend e a x n hf]

private theorem coreRename (p : Formula) (r : Nat→Nat) (h : Core p) :
    Core (p.rename r) := by
  induction p generalizing r with
  | atom i xs =>
    unfold Core at h
    split at h <;> try contradiction
    all_goals simp_all only [Formula.atom.injEq]
    all_goals trivial
  | bot => trivial
  | imp p q ih jh=>exact ⟨ih r h.1,jh r h.2⟩
  | all p ih=>exact ih (liftRen r) h

private theorem coreConj {p q : Formula} (hp : Core p) (hq : Core q) :
    Core (p.conj q) := by exact ⟨⟨hp,⟨hq,trivial⟩⟩,trivial⟩

theorem cutClaimCore (m k : Nat) : Core (cutClaim m k) := by
  have hm : Core (finiteCutFormula m k) := coreConj (by trivial) (by trivial)
  have hl : Core orderTemplate := by trivial
  have hq : Core (rowAtom m (.var 0)) := by trivial
  exact ⟨⟨hm,⟨⟨hl,coreRename _ _ hm,coreRename _ _ hq⟩,hq⟩⟩,hm,hq⟩

theorem cutFormulaParity {U : Type} (M : U→Nat→Prop) (s : IndexEnv U)
    (a : Env) (m k : Nat) :
    (cutFormula m k).holdsIndexed M a s ↔
      ∀ S : U,Holds (arithmeticModel (sourceSets M (s.update (m+1) S)))
        (sourceEnv [] a) (cutClaim m k) := by
  change (∀ S, (canonical actualAtoms [] [] (cutClaim m k)).holdsIndexed M a (s.update (m+1) S)) ↔ _
  apply forall_congr' fun S=>?_
  exact ((canonicalSpec actualAtoms [] [] _ (by simp)).1).coreHolds M _ (by simp [good]) (cutClaimCore m k) a

def cutDomain (m k t : Nat) : Prop :=
  Buchholz.Legal (Buchholz.uncode t) ∧
    Buchholz.LT (Buchholz.uncode t) (Buchholz.D 0 (Buchholz.B m k))

def cutLess (u t : Nat) : Prop := Buchholz.LT (Buchholz.uncode u) (Buchholz.uncode t)

theorem cutClaimExact (V : Nat→Buchholz.Term→Prop) (ν : Nat→Nat) (m k : Nat) :
    Holds (arithmeticModel V) ν (cutClaim m k) ↔
      ((∀ t, cutDomain m k t →
        (∀ u,cutLess u t→cutDomain m k u→V m (Buchholz.uncode u)) →
        V m (Buchholz.uncode t)) →
        ∀ t,cutDomain m k t→V m (Buchholz.uncode t)) := by
  unfold cutClaim transfinite
  change (Holds _ _ (progress _ _ _)→Holds _ _ (subset _ _)) ↔ _
  have step : Holds (arithmeticModel V) ν (progress (finiteCutFormula m k) orderTemplate (rowAtom m (.var 0))) ↔
      ∀ t,cutDomain m k t →
        (∀ u,cutLess u t→cutDomain m k u→V m (Buchholz.uncode u)) →
        V m (Buchholz.uncode t) := by
    unfold progress predecessors underY orderTemplate
    change (∀ t,Holds _ (extend t ν) (finiteCutFormula m k) →
      (∀ u,Holds _ (extend u (extend t ν)) (ltAtom (.var 0) (.var 1)) →
        Holds _ (extend u (extend t ν)) ((finiteCutFormula m k).rename (liftRen Nat.succ)) →
        Holds _ (extend u (extend t ν)) ((rowAtom m (.var 0)).rename (liftRen Nat.succ))) →
      Holds _ (extend t ν) (rowAtom m (.var 0))) ↔ _
    simp only [holdsRename,finiteCutFormulaExact,holdsRow,holdsLT,Argument.denote,Function.comp_apply,liftRen,extend,cutLess,cutDomain]
  have result : Holds (arithmeticModel V) ν (subset (finiteCutFormula m k) (rowAtom m (.var 0))) ↔
      ∀ t,cutDomain m k t→V m (Buchholz.uncode t) := by
    unfold subset
    change (∀ t,Holds _ (extend t ν) (finiteCutFormula m k)→Holds _ (extend t ν) (rowAtom m (.var 0))) ↔ _
    simp only [finiteCutFormulaExact,holdsRow,Argument.denote,extend,cutDomain]
  rw [step,result]

/-- The literal target asserts exactly progressive-subset induction on
the genuine coded finite Buchholz cut, over any indexed set roster.
No additional accessibility rows occur in the target. -/
theorem cutFormulaExact {U : Type} (M : U→Nat→Prop) (s : IndexEnv U)
    (a : Env) (m k : Nat) :
    (cutFormula m k).holdsIndexed M a s ↔
      ∀ S : U,
        (∀ t,cutDomain m k t →
          (∀ u,cutLess u t→cutDomain m k u→M S u)→M S t) →
        ∀ t,cutDomain m k t→M S t := by
  rw [cutFormulaParity]
  apply forall_congr' fun S=>?_
  rw [cutClaimExact]
  simp [sourceSets,IndexEnv.update,Buchholz.code_uncode]

#print axioms cutFormulaExact
#print axioms cutFormulaParity
end ParameterFreeReaders.ObjectID.Named
