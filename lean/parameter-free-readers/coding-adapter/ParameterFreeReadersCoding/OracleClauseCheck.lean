import ParameterFreeReadersCoding.OracleClauseLogic
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace ParameterFreeReaders.Buchholz.ID.ND
open Candidates (liftN liftN_env useSequent)
open PRSource (graphAtom)
open ParameterFreeReaders.PackedWords (lengthPR)
open Candidates.ND (Derives hyp imp impIntro impElim andIntro andLeft andRight allIntro allElim)
variable {B : Bank} {truth : Nat→List Nat→Bool}

/-- A finite local condition on a list of table cells. Its conclusion
is an arbitrary actual NNF formula over the finitely many numerical
variables, containing only earlier row predicates. -/
structure OracleClause where
  cells : CellTerms
  result : Formula

def varArity : List Nat→Nat
  | []=>0
  | i::is=>max (i+1) (varArity is)

theorem varArityBound (is : List Nat) (i : Nat) (hi : i∈is) : i<varArity is := by
  induction is with
  | nil=>cases hi
  | cons j js ih=>
    rcases List.mem_cons.mp hi with rfl|h
    · unfold varArity; omega
    · have h:=ih h; unfold varArity; omega

def OracleClause.arity (c : OracleClause) : Nat :=
  varArity (c.result.free++c.cells.flatMap (fun (k,z)=>k.free++z.free))

theorem OracleClause.resultBound (c : OracleClause) : ∀ i∈c.result.free,i<c.arity :=
  fun i hi=>varArityBound _ _ (List.mem_append.mpr (Or.inl hi))

theorem OracleClause.cellBound (c : OracleClause) (k z : NTerm) (h : (k,z)∈c.cells) :
    ∀ i∈k.free++z.free,i<c.arity :=
  fun i hi=>varArityBound _ _ (List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr ⟨(k,z),h,hi⟩)))

def OracleClause.matrix (lt : Nat) (c : OracleClause) (u n : NTerm) : Formula :=
  impChain (lookupRoster (u.rename (fun i=>c.arity+i)) c.cells++
    boundRoster lt (n.rename (fun i=>c.arity+i)) c.cells) c.result

def OracleClause.check (lt : Nat) (c : OracleClause) (u n : NTerm) : Formula :=
  closeN c.arity (c.matrix lt u n)

theorem lookupRosterSubst (u : NTerm) (xs : CellTerms) (σ : Nat→NTerm) :
    (lookupRoster u xs).map (Formula.subst σ)=lookupRoster (u.subst σ) (xs.subst σ) := by
  unfold lookupRoster CellTerms.subst
  rw [List.map_map,List.map_map]
  apply List.map_congr_left
  intro x _
  rcases x with ⟨k,z⟩
  simp [Function.comp_def,graphSubst]

theorem boundRosterSubst (lt : Nat) (n : NTerm) (xs : CellTerms) (σ : Nat→NTerm) :
    (boundRoster lt n xs).map (Formula.subst σ)=boundRoster lt (n.subst σ) (xs.subst σ) := by
  unfold boundRoster CellTerms.subst
  rw [List.map_map,List.map_map]
  apply List.map_congr_left
  intro x _
  rcases x with ⟨k,z⟩
  rfl

theorem OracleClause.liftCells (c : OracleClause) (σ : Nat→NTerm) :
    c.cells.subst (liftN c.arity σ)=c.cells := by
  unfold CellTerms.subst
  calc
    _=c.cells.map id := by
      apply List.map_congr_left
      intro x hx
      rcases x with ⟨k,z⟩
      change (k.subst (liftN c.arity σ),z.subst (liftN c.arity σ))=(k,z)
      congr 1
      · calc
          _=k.subst NTerm.var := by
            apply NTerm.subst_congr
            intro i hi
            exact liftNBelow _ _ _ (c.cellBound _ _ hx i (List.mem_append.mpr (Or.inl hi)))
          _=_:=NTerm.subst_var _
      · calc
          _=z.subst NTerm.var := by
            apply NTerm.subst_congr
            intro i hi
            exact liftNBelow _ _ _ (c.cellBound _ _ hx i (List.mem_append.mpr (Or.inr hi)))
          _=_:=NTerm.subst_var _
    _=_:=List.map_id _

theorem OracleClause.matrixSubst (lt : Nat) (c : OracleClause) (u n : NTerm) (σ : Nat→NTerm) :
    (c.matrix lt u n).subst (liftN c.arity σ)=c.matrix lt (u.subst σ) (n.subst σ) := by
  unfold OracleClause.matrix
  rw [impChainSubst,List.map_append,lookupRosterSubst,boundRosterSubst,OracleClause.liftCells]
  have e : c.result.subst (liftN c.arity σ)=c.result := by
    calc
      _=c.result.subst NTerm.var := by apply Formula.subst_congr; intro i hi; exact liftNBelow _ _ _ (c.resultBound _ hi)
      _=_:=Formula.subst_var _
  rw [e]
  have h (t : NTerm) : (t.rename (fun i=>c.arity+i)).subst (liftN c.arity σ)=
      (t.subst σ).rename (fun i=>c.arity+i) := by
    rw [NTerm.rename_subst,NTerm.subst_rename]
    congr 1
    funext i
    exact liftN_env c.arity i σ
  rw [h,h]

theorem OracleClause.checkSubst (lt : Nat) (c : OracleClause) (u n : NTerm) (σ : Nat→NTerm) :
    (c.check lt u n).subst σ=c.check lt (u.subst σ) (n.subst σ) := by
  unfold OracleClause.check
  rw [closeNSubst,OracleClause.matrixSubst]

theorem OracleClause.checkAt (lt : Nat) (c : OracleClause) (u n : NTerm) (σ : Nat→NTerm) :
    (c.matrix lt u n).subst (slotSub c.arity σ)=
      impChain (lookupRoster u (c.cells.subst σ)++boundRoster lt n (c.cells.subst σ)) (c.result.subst σ) := by
  unfold OracleClause.matrix
  rw [impChainSubst,List.map_append,lookupRosterSubst,boundRosterSubst,slotSubShift,slotSubShift]
  have e : c.result.subst (slotSub c.arity σ)=c.result.subst σ := by
    apply Formula.subst_congr
    intro i hi
    unfold slotSub
    rw [ite_eq_left_iff.mpr (fun h=>False.elim (h (c.resultBound _ hi)))]
  have ec : c.cells.subst (slotSub c.arity σ)=c.cells.subst σ := by
    unfold CellTerms.subst
    apply List.map_congr_left
    intro x hx
    rcases x with ⟨k,z⟩
    change (k.subst (slotSub c.arity σ),z.subst (slotSub c.arity σ))=(k.subst σ,z.subst σ)
    congr 1
    · apply NTerm.subst_congr
      intro i hi
      unfold slotSub
      rw [ite_eq_left_iff.mpr (fun h=>False.elim (h (c.cellBound _ _ hx i (List.mem_append.mpr (Or.inl hi)))))]
    · apply NTerm.subst_congr
      intro i hi
      unfold slotSub
      rw [ite_eq_left_iff.mpr (fun h=>False.elim (h (c.cellBound _ _ hx i (List.mem_append.mpr (Or.inr hi)))))]
  rw [e,ec]

noncomputable def checkClauseElim (lt : Nat) (c : OracleClause) (u n : NTerm) (σ : Nat→NTerm) (Γ : Sequent)
    (d : Derives B truth Γ (c.check lt u n))
    (h : ∀ f∈lookupRoster u (c.cells.subst σ)++boundRoster lt n (c.cells.subst σ),Derives B truth Γ f) :
    Derives B truth Γ (c.result.subst σ) := by
  have e:=closeNElim c.arity (c.matrix lt u n) σ Γ d
  rw [OracleClause.checkAt] at e
  exact impChainElim _ _ Γ e h

#print axioms checkClauseElim
#print axioms OracleClause.checkSubst
end ParameterFreeReaders.Buchholz.ID.ND
