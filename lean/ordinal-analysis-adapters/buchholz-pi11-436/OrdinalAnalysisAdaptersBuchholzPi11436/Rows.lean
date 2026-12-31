import L2Logic.Pi11AccessibilityPR
import ParameterFreeReadersCoding.BuchholzLegality
import ParameterFreeReaders.BuchholzRows

/-! Literal Π¹₁-CA₀ row bank for the conventional finite Buchholz
syntax. The arithmetical predicates are the very same PR functions
used in the finite-ID reader development. -/
set_option autoImplicit false
namespace ParameterFreeReaders.ObjectID.Pi11
open L2Logic.L2 L2Logic.Arithmetized L2Logic.Pi11CA0.Accessibility
open Aperture.Bridge Aperture.Code
open ParameterFreeReaders

def prior : Nat → Relation 1
  | 0 => .imp (.check .zero) (.check .zero)
  | i+1 => .and (prior i)
      (.all (.imp (.check (Buchholz.three Buchholz.firstGeneratorPR
        (.proj 1) (constant i) (.proj 0))) (.mem (i+1) (.proj 0))))

def guardRel (i : Nat) : Relation 1 :=
  .and (.check Buchholz.legalPR)
    (.and (.check (two Buchholz.OPR (constant i) (.proj 0))) (prior i))

def edgeRel : Relation 2 := .check Buchholz.comparePR

private theorem priorNames (i X : Nat) : X∈(prior i).setNames → 1≤X ∧ X≤i := by
  induction i with
  | zero => simp [prior,Relation.setNames]
  | succ i ih =>
    simp [prior,Relation.and,Relation.setNames]
    intro h
    rcases h with h|h
    · have := ih h
      omega
    · omega

private theorem guardNames (i X : Nat) : X∈(guardRel i).setNames → 1≤X ∧ X≤i := by
  simpa [guardRel,Relation.and,Relation.setNames] using priorNames i X

def row (i : Nat) : Data :=
  fromRelations (i+1) 0 (by omega) (guardRel i) edgeRel
    ⟨fun h=>by have := guardNames i (i+1) h; omega, by simp [edgeRel,Relation.setNames]⟩
    ⟨fun h=>by have := guardNames i 0 h; omega, by simp [edgeRel,Relation.setNames]⟩

/-- Each row is literally a theorem of Π¹₁-CA₀. -/
theorem rowDerives (i : Nat) : L2Logic.Pi11CA0.Derives (rowExists (row i)) :=
  rowExistsDerives _

theorem rowBound (i X : Nat) : X∈(rowSpec (row i)).freeSetVars → X≤i+1 := by
  intro h
  have hM : ∀ X∈(row i).M.freeSetVars, X≤i := by
    intro X h
    change X∈((guardRel i).compile _).freeSetVars at h
    rw [Relation.compileSetNames] at h
    exact (guardNames i X h).2
  have hL : (row i).L.freeSetVars=[] := by
    change ((edgeRel).compile _).freeSetVars=[]
    rw [Relation.compileSetNames]
    rfl
  have hs : ((row i).M.subst0 (row i).x (.var (row i).y)).freeSetVars = (row i).M.freeSetVars :=
    -- exposed below by the elementary syntax identity used in the row proof
    by
      generalize (row i).M=p
      generalize (row i).x=x
      generalize (row i).y=y
      induction p <;> simp_all [Form.subst0,Form.freeSetVars]
      split <;> simp_all [Form.freeSetVars]
  simp only [rowSpec,Form.and,least,prog,L2Logic.Pi11CA0.Accessibility.pred,my,mem,Form.freeSetVars,List.mem_append,
    List.mem_cons,List.not_mem_nil,or_false,List.mem_filter,bne_iff_ne,hL,hs] at h
  have hw : (row i).W=i+1 := rfl
  have hx : (row i).X=0 := rfl
  simp [hw,hx] at h
  grind

def bank (n : Nat) : List Data := (List.range n).map row

private theorem bankFreshGen (base n : Nat) (Γ : List Form)
    (hΓ : ∀ f∈Γ, ∀ X∈f.freeSetVars,X≤base) :
    BankFresh Γ ((List.range n).map (fun j=>row (base+j))) := by
  induction n generalizing Γ base with
  | zero => trivial
  | succ n ih =>
    rw [List.range_succ_eq_map]
    simp only [List.map_cons,List.map_map,Function.comp_def,Nat.add_zero]
    change BankFresh Γ (row base :: (List.range n).map (fun j=>row (base+(j+1))))
    constructor
    · intro f hf hh
      have h := hΓ f hf _ hh
      change base+1≤base at h
      omega
    · have he : (fun j=>row (base+(j+1))) = fun j=>row ((base+1)+j) := by
        funext j; congr 1; omega
      rw [he]
      apply ih
      intro f hf X hX
      rcases List.mem_append.mp hf with h|h
      · have := hΓ f h X hX; omega
      · have he : f=rowSpec (row base) := by simpa using h
        subst f
        exact rowBound base X hX

theorem bankFresh (n : Nat) : BankFresh [] (bank n) := by
  simpa [bank] using bankFreshGen 0 n [] (by simp)

theorem bankDerives (n : Nat) :
    L2Logic.Pi11CA0.Derives (existsBank (bank n) (allRows (bank n))) :=
  finiteBankDerives _ (bankFresh n)

#print axioms rowDerives
#print axioms bankDerives
end ParameterFreeReaders.ObjectID.Pi11

namespace ParameterFreeReaders.ObjectID.Pi11
open L2Logic.Arithmetized L2Logic.L2 L2Logic.Indexed
open Aperture.Bridge Aperture.Code

attribute [local irreducible] Buchholz.firstGeneratorPR Buchholz.OPR Buchholz.comparePR Buchholz.legalPR

/-- The compiler's relation predicates are precisely the existing
ObjectID arithmetic model, with coded earlier-row witnesses. -/

theorem priorExact {U : Type} (M : U→Nat→Prop) (s : IndexEnv U)
    (i t : Nat) :
    Relation.holds M s (prior i) (fun _=>t) ↔
      ∀ j<i, ∀ u : Nat, Buchholz.uncode u∈Buchholz.F j (Buchholz.uncode t) →
        M (s (j+1)) u := by
  induction i with
  | zero => simp [prior,Relation.holds,PR.eval]
  | succ i ih =>
    rw [prior,Relation.holds_and,ih]
    change (_ ∧ ∀ u : Nat,
      (Buchholz.three Buchholz.firstGeneratorPR (.proj 1) (constant i) (.proj 0)).eval
        (cons u (fun _ : Fin 1=>t))=1 → M (s (i+1)) u) ↔ _
    have exactF (u : Nat) : (Buchholz.three Buchholz.firstGeneratorPR (.proj 1) (constant i) (.proj 0)).eval
        (cons u (fun _ : Fin 1=>t))=1 ↔
        Buchholz.uncode u∈Buchholz.F i (Buchholz.uncode t) := by
      rw [Buchholz.runThree]
      rw [runConstant]
      change Buchholz.eval3 Buchholz.firstGeneratorPR t i u=1 ↔ _
      rw [Buchholz.firstGeneratorPRExact]
      by_cases h : Buchholz.uncode u∈Buchholz.F i (Buchholz.uncode t) <;> simp [h]
    simp only [exactF]
    constructor
    · intro h j hj u hu
      by_cases hji : j<i
      · exact h.1 j hji u hu
      · have e : j=i := by omega
        subst j
        exact h.2 u hu
    · intro h
      exact ⟨fun j hj=>h j (by omega),h i (by omega)⟩

theorem guardExact {U : Type} (M : U→Nat→Prop) (s : IndexEnv U)
    (i t : Nat) :
    Relation.holds M s (guardRel i) (fun _=>t) ↔
      Buchholz.M (fun j v=>M (s (j+1)) (Buchholz.code v)) i (Buchholz.uncode t) := by
  unfold guardRel Buchholz.M
  rw [Relation.holds_and,Relation.holds_and,priorExact]
  have hl : Relation.holds M s (.check Buchholz.legalPR) (fun _=>t) ↔
      Buchholz.Legal (Buchholz.uncode t) := by
    have eq : (fun _ : Fin 1=>t)=cons t Fin.elim0 := by
      funext j; exact Fin.cases rfl (fun i=>Fin.elim0 i) j
    rw [eq]
    exact Buchholz.legalPRExact t
  have ho : Relation.holds M s (.check (two Buchholz.OPR (constant i) (.proj (0 : Fin 1)))) (fun _=>t) ↔
      Buchholz.O i (Buchholz.uncode t) := by
    change (two Buchholz.OPR (constant i) (.proj 0)).eval (fun _=>t)=1 ↔ _
    rw [runTwo]
    rw [runConstant]
    change test Buchholz.OPR i t=1 ↔ _
    rw [Buchholz.OPRExact]
    by_cases h : Buchholz.O i (Buchholz.uncode t) <;> simp [h]
  rw [hl,ho]
  constructor
  · rintro ⟨hL,hO,h⟩
    refine ⟨hL,hO,?_⟩
    intro j hj v hv
    exact h j hj (Buchholz.code v) (by simpa [Buchholz.uncode_code] using hv)
  · rintro ⟨hL,hO,h⟩
    refine ⟨hL,hO,?_⟩
    intro j hj u hu
    simpa [Buchholz.code_uncode] using h j hj _ hu

theorem edgeExact {U : Type} (M : U→Nat→Prop) (s : IndexEnv U)
    (u t : Nat) :
    Relation.holds M s edgeRel (cons u (fun _ : Fin 1=>t)) ↔
      Buchholz.LT (Buchholz.uncode u) (Buchholz.uncode t) := by
  have eq : (fun _ : Fin 1=>t)=cons t Fin.elim0 := by
    funext j; exact Fin.cases rfl (fun i=>Fin.elim0 i) j
  rw [eq]
  change test Buchholz.comparePR u t=1 ↔ _
  rw [Buchholz.comparePRExact]
  unfold Buchholz.beforeCode
  rw [← Buchholz.before_iff]
  cases Buchholz.before (Buchholz.uncode u) (Buchholz.uncode t) <;> simp

theorem guardFormulaExact {U : Type} (M : U→Nat→Prop) (s : IndexEnv U)
    (i : Nat) (a : PALogic.Spec.PA.Env) :
    ((row i).M).holdsIndexed M a s ↔
      Buchholz.M (fun j v=>M (s (j+1)) (Buchholz.code v)) i (Buchholz.uncode (a 1)) := by
  change ((guardRel i).compile (fun _=>.var 1)).holdsIndexed M a s ↔ _
  rw [Relation.compile_holds]
  exact guardExact M s i (a 1)

theorem predecessorGuardFormulaExact {U : Type} (M : U→Nat→Prop) (s : IndexEnv U)
    (i : Nat) (a : PALogic.Spec.PA.Env) :
    (L2Logic.Pi11CA0.Accessibility.my (row i)).holdsIndexed M a s ↔
      Buchholz.M (fun j v=>M (s (j+1)) (Buchholz.code v)) i (Buchholz.uncode (a 0)) := by
  rw [L2Logic.Pi11CA0.Accessibility.my,holds_subst0 M _ _ _ (row i).safeY]
  rw [guardFormulaExact]
  rfl

theorem edgeFormulaExact {U : Type} (M : U→Nat→Prop) (s : IndexEnv U)
    (i : Nat) (a : PALogic.Spec.PA.Env) :
    ((row i).L).holdsIndexed M a s ↔
      Buchholz.LT (Buchholz.uncode (a 0)) (Buchholz.uncode (a 1)) := by
  change (edgeRel.compile (fun j=>if j.val=0 then .var 0 else .var 1)).holdsIndexed M a s ↔ _
  rw [Relation.compile_holds]
  have eq : (fun j : Fin 2=>((if j.val=0 then PALogic.Spec.PA.Term.var 0 else .var 1).eval a))=
      cons (a 0) (fun _ : Fin 1=>a 1) := by
    funext j
    refine Fin.cases rfl (fun j=>?_ ) j
    exact Fin.cases rfl (fun j=>Fin.elim0 j) j
  rw [eq]
  exact edgeExact M s (a 0) (a 1)

#print axioms guardFormulaExact
#print axioms predecessorGuardFormulaExact
#print axioms edgeFormulaExact
#print axioms guardExact
#print axioms edgeExact
end ParameterFreeReaders.ObjectID.Pi11
