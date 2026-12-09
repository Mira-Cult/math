import TMLibPA.CertifiedArithmetic
import StairCore.ObjectConPACap
import StairCore.FormScope
import TMLibPA.QuantifierBounds

namespace StairCore.ObjectConPA
open BeeperPA.Spec.PA BeeperPA.PAControls BeeperPA.Spec.TraceEncoding
open TMLibPA.CertifiedArithmetic StairCore.ObjectCon
set_option autoImplicit false

theorem conjList_projection (L : List Form) (p : Form) (hp : p ∈ L) :
    Derives (.imp (conjList L) p) := by
  induction L with
  | nil => contradiction
  | cons a as ih =>
    cases as with
    | nil =>
      have e : p=a := by simpa using hp
      subst p
      exact imp_id _
    | cons b bs =>
      rcases List.mem_cons.mp hp with e|hm
      · subst p
        exact and_left _ _
      · exact imp_syl (and_right _ _) (ih hm)

def gvars (g : Goal) : List Nat := g.args.flatMap CExpr.vars

theorem padded_member (g : Goal) (hg : g.args.length≤4) (a : CExpr) (ha : a ∈ g.args) :
    ∃ j < 4, (a,j) ∈ (paddedArgs g).zipIdx := by
  obtain ⟨j,hj,he⟩ := List.mem_iff_getElem.mp ha
  have hjp : j < (paddedArgs g).length := by simp [paddedArgs,List.length_take]; omega
  have hp : (paddedArgs g)[j] = g.args[j] :=
    (List.getElem_take (xs:=g.args++List.replicate 4 (CExpr.num 0)) (j:=4) (h:=hjp)).trans
      (List.getElem_append_left hj)
  refine ⟨j,by omega,List.mk_mem_zipIdx_iff_getElem?.mpr ?_⟩
  rw [List.getElem?_eq_getElem hjp,hp,he]

theorem actual_row_bound (g : Goal) (hg : g.args.length≤4) (hgok : goalOK g = true)
    (i : Term) (k : Nat) (hk : k ∈ gvars g) :
    Derives (.imp (row i g) (lex (.var (12+k)) capTerm)) := by
  obtain ⟨a,ha,hk⟩ := List.mem_flatMap.mp hk
  obtain ⟨j,hj,hm⟩ := padded_member g hg _ ha
  have ok : termOK a = true := List.all_eq_true.mp hgok _ ha
  have hn := argument_fresh a (termOK_exact ok)
  have ah : slot (j+1) i (shift 12 a) ∈
      slot 0 i (.num g.tag) :: (paddedArgs g).zipIdx.map
        (fun (x,y) => slot (y+1) i (shift 12 x)) :=
    List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(a,j),hm,rfl⟩)
  exact imp_syl (conjList_projection _ _ ah)
    (slot_parameter_bound (j+1) (by omega) i 12 k a hk hn)

theorem capTerm_small : ∀ k ∈ capTerm.vars, k<11 := by decide

theorem actual_premise_bound (g : Goal) (hg : g.args.length≤4) (hgok : goalOK g = true)
    (k : Nat) (hk : k ∈ gvars g) :
    Derives (.imp (premise g) (lex (.var (12+k)) capTerm)) := by
  have hk8 : k<8 := by
    obtain ⟨a,ha,hk⟩ := List.mem_flatMap.mp hk
    exact termOK_exact (List.all_eq_true.mp hgok _ ha) _ hk
  have hcap : 20 ∉ capTerm.vars := fun h => by have H := capTerm_small 20 h; omega
  have hvar : 20 ≠ 12+k := by omega
  have hfree : 20 ∉ (lex (.var (12+k)) capTerm).freeVars :=
    by simp [lex,Form.freeVars,Term.vars,hvar,hcap]
  exact from_exists 20 hfree (imp_syl (and_right _ _) (actual_row_bound g hg hgok (.var 20) k hk))

def literalBody (c : Clause) : Form :=
  conjList (row (.var 11) c.head :: (c.tests.map shiftTest ++ c.premises.map premise))

def arityOK (c : Clause) : Bool :=
  (c.head.args.length ≤ 4) && c.premises.all (fun g => g.args.length ≤ 4)

theorem whole_stock_arity : clauses.all arityOK = true := by decide

theorem literalBody_bound (c : Clause) (hc : c ∈ clauses) (k : Nat)
    (hk : k ∈ (c.head :: c.premises).flatMap gvars) :
    Derives (.imp (literalBody c) (lex (.var (12+k)) capTerm)) := by
  have hg := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp clause_table_ok c hc)).1)
  have ha := List.all_eq_true.mp whole_stock_arity c hc
  simp only [arityOK,Bool.and_eq_true_iff,List.all_eq_true,decide_eq_true_eq] at ha
  obtain ⟨g,hm,hgv⟩ := List.mem_flatMap.mp hk
  rcases List.mem_cons.mp hm with eq|hm
  · subst g
    exact imp_syl (conjList_projection _ (row (.var 11) c.head) (by simp))
      (actual_row_bound c.head ha.1 hg.1 (.var 11) k hgv)
  · have hp : premise g ∈ row (.var 11) c.head :: (c.tests.map shiftTest ++ c.premises.map premise) :=
      List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map.mpr ⟨g,hm,rfl⟩))
    exact imp_syl (conjList_projection _ _ hp)
      (actual_premise_bound g (ha.2 _ hm) (List.all_eq_true.mp hg.2 _ hm) k hgv)

def clauseSupport (c : Clause) : List Nat := (c.head :: c.premises).flatMap gvars
def testSupport : Test → List Nat
  | .neq a b => a.vars ++ b.vars

def supportedTests (c : Clause) : Bool :=
  (c.tests.flatMap testSupport).all (fun k => (clauseSupport c).contains k)

theorem supportedTests_stock : clauses.all supportedTests = true := by decide

theorem literalBody_absent (c : Clause) (hc : c ∈ clauses) (k : Nat)
    (hk : k ∉ clauseSupport c) : 12+k ∉ (literalBody c).freeVars := by
  let P (x : Nat) := x ≠ 12+k
  have notRail (i : Nat) (_ : 0<i) (hi : i≤10) : P i := by unfold P; omega
  have inSupport (g : Goal) (hm : g ∈ c.head::c.premises) :
      ∀ a ∈ g.args, InTerm P (shift 12 a) := by
    intro a ha
    apply shiftIn
    intro j hj
    intro he
    have h : j=k := by omega
    subst j
    exact hk (List.mem_flatMap.mpr ⟨g,hm,List.mem_flatMap.mpr ⟨a,ha,hj⟩⟩)
  have cp (x : Nat) (hx : x ∈ c.tests.flatMap testSupport) : x ∈ clauseSupport c :=
    List.contains_iff_mem.mp (List.all_eq_true.mp
      (List.all_eq_true.mp supportedTests_stock c hc) x hx)
  have free : InForm P (literalBody c) := by
    unfold literalBody
    apply conjIn
    intro f hf
    rcases List.mem_cons.mp hf with rfl|hf
    · exact within_row_core (inSupport _ (by simp)) notRail
        (varIn (by unfold P; omega))
    · rcases List.mem_append.mp hf with ht|hg
      · obtain ⟨t,htInput,eq⟩ := List.mem_map.mp ht
        subst f
        cases t with
        | neq a b =>
          have hn (j : Nat) (hj : j ∈ testSupport (.neq a b)) : 12+j ≠ 12+k := by
            intro he
            have he' : j=k := by omega
            subst j
            exact hk (cp k (List.mem_flatMap.mpr ⟨.neq a b,htInput,hj⟩))
          exact notIn (eqIn (shiftIn (fun j hj => hn j (List.mem_append_left _ hj)))
            (shiftIn (fun j hj => hn j (List.mem_append_right _ hj))))
      · obtain ⟨g,hgInput,eq⟩ := List.mem_map.mp hg
        subst f
        unfold premise
        apply bExIn (P:=P) (y:=20) (varIn (by unfold P; omega))
        apply within_row_core (fun a ha => termLift
          (inSupport g (List.mem_cons_of_mem _ hgInput) a ha) (fun _ h => Or.inl h))
          (fun j hj hj' => Or.inl (notRail j hj hj'))
        exact varIn (Or.inr rfl)
  intro h
  exact free _ h rfl

def localVariables : List Nat := (List.range 8).map (12+·)

theorem local_no_duplicates : localVariables.Nodup := by decide

def boundedLiteralClause (c : Clause) : Form :=
  TMLibPA.QuantifierBounds.bounded (.succ capTerm) localVariables (literalBody c)

theorem literal_clause_unbounded (c : Clause) :
    TMLibPA.QuantifierBounds.unbounded localVariables (literalBody c) = clauseAt c := rfl

theorem literal_clause_bound_equiv (c : Clause) (hc : c ∈ clauses) :
    Derives (.iff (clauseAt c) (boundedLiteralClause c)) := by
  rw [← literal_clause_unbounded]
  apply TMLibPA.QuantifierBounds.bound_all_iff _ _ _ local_no_duplicates
  · intro n hn hN
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hn
    have H := capTerm_small (12+k) hN
    omega
  · intro n hn
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hn
    by_cases h : k ∈ clauseSupport c
    · exact .inl (literalBody_bound _ hc _ h)
    · exact .inr (literalBody_absent _ hc _ h)
  · exact zero_lt_succ _

def boundedRows : Form :=
  Form.bAll 11 (.succ (.var 0)) (disjList (clauses.map boundedLiteralClause))

def unboundedProofOf (result : CExpr) : Form := (List.range 11).foldr Form.ex
  (Form.and allRows (row (.var 0) (gP result)))

def boundedProofOf (result : CExpr) : Form := (List.range 11).foldr Form.ex
  (Form.and boundedRows (row (.var 0) (gP result)))

abbrev boundedProof : Form := boundedProofOf bottom

theorem rows_iff_bounded : Derives (.iff allRows boundedRows) := by
  apply and_intro
  · apply TMLibPA.QuantifierBounds.bounded_all_mono
    exact TMLibPA.QuantifierBounds.disjunction_map_mono clauses _ _ (fun c hc =>
      iff_mp (literal_clause_bound_equiv c hc))
  · apply TMLibPA.QuantifierBounds.bounded_all_mono
    exact TMLibPA.QuantifierBounds.disjunction_map_mono clauses _ _ (fun c hc =>
      iff_mpr (literal_clause_bound_equiv c hc))

theorem proof_of_iff_bounded (result : CExpr) :
    Derives (.iff (unboundedProofOf result) (boundedProofOf result)) := by
  unfold unboundedProofOf boundedProofOf
  apply and_intro
  · exact TMLibPA.QuantifierBounds.exists_list_mono (List.range 11)
      (and_context (imp_syl (and_left _ _) (iff_mp rows_iff_bounded)) (and_right _ _))
  · exact TMLibPA.QuantifierBounds.exists_list_mono (List.range 11)
      (and_context (imp_syl (and_left _ _) (iff_mpr rows_iff_bounded)) (and_right _ _))

theorem proof_iff_bounded : Derives (.iff hasProofOfBottom boundedProof) :=
  proof_of_iff_bounded bottom

/-- Typical closed non-contradiction conclusion, PA's 0+0=0 axiom.
Tests use of the same finite proof dialect at an independently named output. -/
def zeroAddConclusion : CExpr := eqn (ta tz tz) tz

theorem zero_add_endpoint_iff :
    Derives (.iff (unboundedProofOf zeroAddConclusion) (boundedProofOf zeroAddConclusion)) :=
  proof_of_iff_bounded zeroAddConclusion

/-- The exact old ConPA is a client of a genuinely bounded proof-code
checker by an equivalence in stock object PA, not an external truth claim. -/
theorem con_iff_bounded : Derives (.iff ConPA (.neg boundedProof)) :=
  and_intro (contrapos (iff_mpr proof_iff_bounded)) (contrapos (iff_mp proof_iff_bounded))

#print axioms zero_add_endpoint_iff
#print axioms con_iff_bounded
#print axioms literal_clause_bound_equiv
#print axioms literalBody_bound
end StairCore.ObjectConPA
