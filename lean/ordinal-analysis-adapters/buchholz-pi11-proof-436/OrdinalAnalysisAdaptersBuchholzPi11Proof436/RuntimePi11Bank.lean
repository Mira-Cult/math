import OrdinalAnalysisAdaptersBuchholzPi11Proof436.RuntimePi11Rows
import ParameterFreeReadersCoding.AnalyticAliasBank
set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open Aperture.Bridge
open L2Logic.Arithmetized L2Logic.L2 L2Logic.Pi11CA0.Accessibility
open _root_.ParameterFreeReaders.Buchholz.ID.ND (analyticGood analyticGoodLower oracleTableRel oracleTableRelLower)

theorem runtimeRowSpecBound (p : PR 2) (op : PR 3) (i : Nat) (R : Formula)
    (h : R.lower i) (X : Nat) (hX : X∈(rowSpec (runtimeRowData p op i R h)).freeSetVars) :
    X≤i := by
  have boundL : X ∈ (edgeFormula p op R).freeSetVars → X<i := fun hX=>nnfRelationSetBound p op i R h 2 _ X hX
  by_cases hL : X ∈ (edgeFormula p op R).freeSetVars
  · exact Nat.le_of_lt (boundL hL)
  · unfold rowSpec least prog pred my mem at hX
    simp only [runtimeRowData,Form.and,Form.imp,Form.freeSetVars,Form.all0,Form.all1,Form.subst0,
      List.mem_append,List.mem_singleton,List.not_mem_nil,List.mem_filter,or_false,false_or,
      bne_iff_ne,hL] at hX
    omega

def runtimeBankRow (p : PR 2) (op : PR 3) (rs : List Formula)
    (h : ∀ i (hi:i<rs.length),rs[i].lower i) (i : Nat) : Data :=
  if hi:i<rs.length then runtimeRowData p op i rs[i] (h i hi)
  else runtimeRowData p op i (.arith 0 [] true) (by trivial)

theorem runtimeBankRowW (p : PR 2) (op : PR 3) (rs : List Formula)
    (h : ∀ i (hi:i<rs.length),rs[i].lower i) (i : Nat) :
    (runtimeBankRow p op rs h i).W=i := by unfold runtimeBankRow; split <;> rfl

theorem runtimeBankRowBound (p : PR 2) (op : PR 3) (rs : List Formula)
    (h : ∀ i (hi:i<rs.length),rs[i].lower i) (i X : Nat)
    (hx : X∈(rowSpec (runtimeBankRow p op rs h i)).freeSetVars) : X≤i := by
  unfold runtimeBankRow at hx
  split at hx <;> exact runtimeRowSpecBound _ _ _ _ _ _ hx

def runtimeBankData (p : PR 2) (op : PR 3) (rs : List Formula)
    (h : ∀ i (hi:i<rs.length),rs[i].lower i) : List Data :=
    (List.range rs.length).map (runtimeBankRow p op rs h)

private theorem rowFreshGen (r : Nat→Data) (hW : ∀ i,(r i).W=i)
    (hB : ∀ i X, X∈(rowSpec (r i)).freeSetVars → X≤i)
    (base n : Nat) (Γ : List Form)
    (hΓ : ∀ f∈Γ,∀ X∈f.freeSetVars,X<base) :
    BankFresh Γ ((List.range n).map (fun j=>r (base+j))) := by
  induction n generalizing Γ base with
  | zero=>trivial
  | succ n ih=>
    rw [List.range_succ_eq_map]
    simp only [List.map_cons,List.map_map,Function.comp_def,Nat.add_zero]
    constructor
    · intro f hf hx
      have hh:=hΓ f hf _ hx
      rw [hW] at hh
      omega
    · have he : (fun j=>r (base+(j+1))) = fun j=>r ((base+1)+j) := by
        funext j; congr 1; omega
      rw [he]
      apply ih
      intro f hf X hx
      rcases List.mem_append.mp hf with hh|hh
      · have hh:=hΓ f hh X hx; omega
      · have e:f=rowSpec (r base):=by simpa using hh
        subst f
        have hh:=hB base X hx
        omega

theorem runtimeBankDataFresh (p : PR 2) (op : PR 3) (rs : List Formula)
    (h : ∀ i (hi:i<rs.length),rs[i].lower i) :
    BankFresh [] (runtimeBankData p op rs h) := by
  simpa [runtimeBankData] using rowFreshGen (runtimeBankRow p op rs h)
    (runtimeBankRowW p op rs h) (runtimeBankRowBound p op rs h) 0 rs.length [] (by simp)

theorem runtimeBankExists (p : PR 2) (op : PR 3) (rs : List Formula)
    (h : ∀ i (hi:i<rs.length),rs[i].lower i) :
    L2Logic.Pi11CA0.Derives (existsBank (runtimeBankData p op rs h)
        (allRows (runtimeBankData p op rs h))) :=
  finiteBankDerives _ (runtimeBankDataFresh p op rs h)

/-- The actual earlier-parameter relations of the analytic reader bank.
The two universal configuration binders are represented by the
existentially labelled edge, not by a different runtime relation. -/
def analyticEdge (D : List ParameterFreeReaders.NamedTy) (n : Nat) : Formula :=
  if n<3 then
    match n with
    | 0=>.arith 0 [.var 0,.var 1] true
    | 1=>.arith ltSymbol [.var 0,.var 1] true
    | _=>.ex (.arith stepSymbol [.var 1,.var 2,.var 0] true)
  else
    let j:=n-3
    let A:=D[j]?.getD .nat
    oracleTableRel (analyticGood ltSymbol eqSymbol (3+D.length)
      (aliasTemplate (codedRuntimeSymbols 2) D.length A))

def analyticEdges (D : List ParameterFreeReaders.NamedTy) : List Formula :=
  List.ofFn (fun j : Fin (3+D.length)=>analyticEdge D j.val)

theorem analyticEdgesLower {D : List ParameterFreeReaders.NamedTy} (bank : ParameterFreeReaders.Acyclic D) :
    ∀ i (hi:i<(analyticEdges D).length), ((analyticEdges D)[i]).lower i := by
  intro i hi
  have hi':i<3+D.length:=by simpa [analyticEdges] using hi
  have he : (analyticEdges D)[i]=analyticEdge D i := by
    exact List.getElem_ofFn (f:=fun j : Fin (3+D.length)=>analyticEdge D j.val) (by simpa using hi')
  rw [he]
  by_cases h:i<3
  · unfold analyticEdge
    rw [ite_eq_left h]
    have he:i=0 ∨ i=1 ∨ i=2:=by omega
    rcases he with rfl|rfl|rfl <;> trivial
  · have hj:i-3<D.length:=by omega
    have hi3:i=3+(i-3):=by omega
    have he:D[i-3]?=some D[i-3]:=List.getElem?_eq_some_iff.mpr ⟨hj,rfl⟩
    have hc:=acyclicLookup bank he
    have hLow:=aliasTemplateLower (codedRuntimeSymbols 2) D.length (i-3) D[i-3]
      hc.1 (by change 2<3+(i-3); omega) hj hc.2.2
    have hR:=oracleTableRelLower
      (analyticGood ltSymbol eqSymbol (3+D.length)
        (aliasTemplate (codedRuntimeSymbols 2) D.length D[i-3]))
      (3+(i-3)) (analyticGoodLower (3+(i-3)) ltSymbol eqSymbol (3+D.length) _ hLow)
    unfold analyticEdge
    rw [ite_eq_right h]
    simp only [he,Option.getD_some]
    rw [←hi3] at hR
    exact hR

/-- Literal finite Π¹₁ comprehension bank for the exact original
history, numerical and labelled-configuration relations and every
named analytic table of a fixed acyclic declaration bank. -/
theorem analyticPi11Bank (history : PR 2) (p : PR 3) {D : List ParameterFreeReaders.NamedTy}
    (bank : ParameterFreeReaders.Acyclic D) :
    L2Logic.Pi11CA0.Derives (existsBank
      (runtimeBankData history p (analyticEdges D) (analyticEdgesLower bank))
      (allRows (runtimeBankData history p (analyticEdges D) (analyticEdgesLower bank)))) :=
  runtimeBankExists history p _ (analyticEdgesLower bank)

#print axioms runtimeBankExists
#print axioms analyticPi11Bank
end ParameterFreeReaders.Buchholz.ID.Candidates
