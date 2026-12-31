import OrdinalAnalysisAdaptersBuchholzPi11Proof436.RuntimePi11Bank
set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open Aperture.Bridge Aperture.Code
open _root_.ParameterFreeReaders.Buchholz.ID.ND (analyticGood oracleTableRel oracleTableRelScope oracleGoodScope relationOperator accessibilityOperatorAt)

theorem ntermEvalCongr (t : NTerm) (e e' : Nat→Nat)
    (h : ∀ j∈t.free,e j=e' j) : t.eval e=t.eval e' := by
  cases t <;> simp_all [NTerm.eval,NTerm.free]

theorem nnfHoldsCongr (truth : Nat→List Nat→Bool) (rows : Nat→Nat→Prop)
    (F : Formula) (e e' : Nat→Nat) (h : ∀ j∈F.free,e j=e' j) :
    nnfHolds truth rows F e ↔ nnfHolds truth rows F e' := by
  induction F generalizing e e' with
  | arith s args b=>
    have hm : args.map (NTerm.eval e)=args.map (NTerm.eval e') := by
      apply List.map_congr_left
      intro t ht
      exact ntermEvalCongr t _ _ (fun j hj=>h j (List.mem_flatMap.mpr ⟨t,ht,hj⟩))
    simp [nnfHolds,hm]
  | row i t b=>
    rw [nnfHolds,nnfHolds,ntermEvalCongr t e e' h]
  | conj F G ih jh | disj F G ih jh =>
    have hF:=ih e e' (fun j hj=>h j (List.mem_append.mpr (Or.inl hj)))
    have hG:=jh e e' (fun j hj=>h j (List.mem_append.mpr (Or.inr hj)))
    simp [nnfHolds,hF,hG]
  | all F ih | ex F ih =>
    have h' : ∀ v,nnfHolds truth rows F (fun i=>match i with | 0=>v | j+1=>e j) ↔
        nnfHolds truth rows F (fun i=>match i with | 0=>v | j+1=>e' j) := by
      intro v
      apply ih
      intro j hj
      cases j with
      | zero=>rfl
      | succ j=>exact h j (mem_bindFree.mpr hj)
    simp only [nnfHolds]
    first | exact forall_congr' h' | exact exists_congr h'

theorem nnfHoldsNeg (truth : Nat→List Nat→Bool) (rows : Nat→Nat→Prop)
    (F : Formula) (e : Nat→Nat) :
    nnfHolds truth rows F.neg e ↔ ¬nnfHolds truth rows F e := by
  induction F generalizing e with
  | arith s args b => cases b <;> cases truth s (args.map (NTerm.eval e)) <;> simp_all [Formula.neg,nnfHolds]
  | row i t b => cases b <;> simp [Formula.neg,nnfHolds]
  | conj F G ih jh =>
    simp only [Formula.neg,nnfHolds,ih,jh]
    classical
    by_cases hf:nnfHolds truth rows F e <;> simp [hf]
  | disj F G ih jh => simp [Formula.neg,nnfHolds,ih,jh]
  | all F ih => simp [Formula.neg,nnfHolds,ih,Classical.not_forall]
  | ex F ih => simp [Formula.neg,nnfHolds,ih]

def edgeEnv (y x : Nat) : Nat→Nat := fun
  | 0=>y
  | 1=>x
  | _=>0

theorem relationOperatorHolds (truth : Nat→List Nat→Bool) (rows : Nat→Nat→Prop)
    (i : Nat) (R : Formula) (hR : ∀ n∈R.free,n<2) (e : Nat→Nat) :
    nnfHolds truth rows (relationOperator i R) e ↔
      ∀ y, nnfHolds truth rows R (edgeEnv y (e 0)) → rows i y := by
  unfold relationOperator
  simp only [nnfHolds,nnfHoldsNeg,NTerm.eval,ite_true]
  apply forall_congr'
  intro y
  have h:=nnfHoldsCongr truth rows R (fun i=>match i with | 0=>y | j+1=>e j) (edgeEnv y (e 0))
    (by
      intro j hj
      have hh:=hR j hj
      have he:j=0 ∨ j=1:=by omega
      rcases he with rfl|rfl <;> rfl)
  constructor
  · intro H hr
    exact H.elim (fun hn=>False.elim (hn (h.mpr hr))) id
  · intro H
    classical
    by_cases hp:nnfHolds truth rows R (edgeEnv y (e 0))
    · exact Or.inr (H hp)
    · exact Or.inl (fun hn=>hp (h.mp hn))

theorem configOperatorHolds (truth : Nat→List Nat→Bool) (rows : Nat→Nat→Prop)
    (i step : Nat) (e : Nat→Nat) :
    nnfHolds truth rows (configOperator i step) e ↔
      ∀ y, nnfHolds truth rows (.ex (.arith step [.var 1,.var 2,.var 0] true))
        (edgeEnv y (e 0)) → rows i y := by
  simp only [configOperator,nnfHolds,NTerm.eval,ite_true,edgeEnv,List.map_cons,List.map_nil]
  constructor
  · intro h y hw
    obtain ⟨l,hl⟩:=hw
    specialize h l y
    rw [hl] at h
    exact h.resolve_left (by decide)
  · intro h l y
    cases hh:truth step [y,e 0,l]
    · exact Or.inl rfl
    · exact Or.inr (h y ⟨l,hh⟩)

theorem analyticOperatorHolds (history : PR 2) (p : PR 3) (rows : Nat→Nat→Prop)
    {D : List ParameterFreeReaders.NamedTy} (bank : ParameterFreeReaders.Acyclic D)
    (i : Nat) (hi:i<(analyticBank bank).operators.length) (e : Nat→Nat) :
    nnfHolds (runtimeTruth history p) rows ((analyticBank bank).operator i) e ↔
      ∀ y,nnfHolds (runtimeTruth history p) rows (analyticEdge D i) (edgeEnv y (e 0)) → rows i y := by
  by_cases h:i<3
  · rw [analyticBankOld bank i h]
    have he:i=0 ∨ i=1 ∨ i=2:=by omega
    rcases he with rfl|rfl|rfl
    · change nnfHolds _ _ (accessibilityOperatorAt 0 0) _ ↔ _
      unfold accessibilityOperatorAt
      change nnfHolds _ _ (relationOperator 0 (.arith 0 [.var 0,.var 1] true)) _ ↔ _
      exact relationOperatorHolds _ _ _ _ (by simp [Formula.free,NTerm.free] <;> omega) _
    · change nnfHolds _ _ (relationOperator 1 (.arith ltSymbol [.var 0,.var 1] true)) _ ↔ _
      exact relationOperatorHolds _ _ _ _ (by simp [Formula.free,NTerm.free] <;> omega) _
    · exact configOperatorHolds _ _ _ _ _
  · have hj:i-3<D.length:=by rw [analyticBankLength] at hi; omega
    let A:=D[i-3]
    have he:D[i-3]?=some A:=List.getElem?_eq_some_iff.mpr ⟨hj,rfl⟩
    have hi3:3+(i-3)=i:=by omega
    have hop:=analyticBankNew bank (i-3) A he
    rw [hi3] at hop
    rw [hop]
    have hScope := oracleTableRelScope
      (analyticGood ltSymbol eqSymbol (3+D.length) (aliasTemplate (codedRuntimeSymbols 2) D.length A))
      (oracleGoodScope _ _ _)
    unfold analyticAliasOperator analyticEdge
    simp only [ite_eq_right h,he,Option.getD_some]
    rw [hi3]
    exact relationOperatorHolds _ _ _ _ hScope _

#print axioms analyticOperatorHolds
end ParameterFreeReaders.Buchholz.ID.Candidates
