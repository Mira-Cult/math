import ParameterFreeReaders.BuchholzIDVirtualRowAxiom
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID

/-- Simultaneous interpretation of row names by unary formulas in a
destination bank. Unary scoping makes it commute with every numerical
binder and substitution. -/
def Formula.mapRows (φ : Nat→Formula) : Formula→Formula
  | .arith s args b=>.arith s args b
  | .row i t true=>(φ i).at t
  | .row i t false=>((φ i).at t).neg
  | .conj p q=>.conj (p.mapRows φ) (q.mapRows φ)
  | .disj p q=>.disj (p.mapRows φ) (q.mapRows φ)
  | .all p=>.all (p.mapRows φ)
  | .ex p=>.ex (p.mapRows φ)

theorem Formula.mapRowsNeg (φ : Nat→Formula) (A : Formula) :
    A.neg.mapRows φ=(A.mapRows φ).neg := by
  induction A with
  | arith => rfl
  | row i t b => cases b <;> simp [Formula.mapRows,Formula.neg,Formula.neg_neg]
  | conj a b ia ib | disj a b ia ib => simp [Formula.mapRows,Formula.neg,ia,ib]
  | all a ia | ex a ia => simp [Formula.mapRows,Formula.neg,ia]

theorem Formula.mapRowsSubst (φ : Nat→Formula) (hφ : ∀ i, ∀ n∈(φ i).free,n=0)
    (A : Formula) (σ : Nat→NTerm) :
    (A.mapRows φ).subst σ=(A.subst σ).mapRows φ := by
  induction A generalizing σ with
  | arith => rfl
  | row i t b =>
    cases b <;> simp only [Formula.mapRows,Formula.subst,Formula.neg_subst,Formula.at_subst,
      Formula.unarySubst _ _ (hφ i)]
  | conj a b ia ib | disj a b ia ib => simp [Formula.mapRows,Formula.subst,ia,ib]
  | all a ia | ex a ia => simp [Formula.mapRows,Formula.subst,ia]

theorem Formula.mapRowsRename (φ : Nat→Formula) (hφ : ∀ i, ∀ n∈(φ i).free,n=0)
    (A : Formula) (r : Nat→Nat) :
    (A.mapRows φ).rename r=(A.rename r).mapRows φ := by
  rw [Formula.rename_as_subst,Formula.mapRowsSubst φ hφ,Formula.rename_as_subst]

theorem Formula.mapRowsAt (φ : Nat→Formula) (hφ : ∀ i, ∀ n∈(φ i).free,n=0)
    (A : Formula) (t : NTerm) :
    (A.mapRows φ).at t=(A.at t).mapRows φ :=
  Formula.mapRowsSubst φ hφ A (argSub t)

theorem Formula.mapRowsInductionFailure (φ : Nat→Formula) (hφ : ∀ i, ∀ n∈(φ i).free,n=0)
    (A : Formula) :
    A.inductionFailure.mapRows φ=(A.mapRows φ).inductionFailure := by
  simp only [Formula.inductionFailure,Formula.mapRows,Formula.mapRowsNeg,←Formula.mapRowsAt φ hφ]
  rw [Formula.shiftParams,←Formula.mapRowsRename φ hφ]
  rfl

theorem MapRowsContextRename (φ : Nat→Formula) (hφ : ∀ i, ∀ n∈(φ i).free,n=0)
    (Γ : Sequent) (r : Nat→Nat) :
    (Γ.map (Formula.mapRows φ)).map (Formula.rename r)=
      (Γ.map (Formula.rename r)).map (Formula.mapRows φ) := by
  simp only [List.map_map,Function.comp_def,Formula.mapRowsRename φ hφ]

def mapPairProof {B : Bank} {truth : Nat→List Nat→Bool}
    (eq : Nat) (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y) (φ : Nat→Formula) (r : RowPair) :
    StandardProof B truth [(Formula.row r.row r.negTerm false).mapRows φ,
      (Formula.row r.row r.posTerm true).mapRows φ,(r.eqFormula eq).neg] :=
  StandardProof.equalityTransport eq hEq (φ r.row) r.negTerm r.posTerm

def mapDischargePairs {B : Bank} {truth : Nat→List Nat→Bool} {Γ : Sequent}
    (eq : Nat) (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y)
    (φ : Nat→Formula) (rs : List RowPair)
    (hr : ∀ r∈rs,Formula.row r.row r.posTerm true∈Γ ∧ Formula.row r.row r.negTerm false∈Γ)
    (d : StandardProof B truth (rs.map (RowPair.eqFormula eq) ++ Γ.map (Formula.mapRows φ))) :
    StandardProof B truth (Γ.map (Formula.mapRows φ)) :=
  match rs with
  | []=>d
  | r::rs =>
    mapDischargePairs eq hEq φ rs (fun a ha=>hr a (List.mem_cons_of_mem _ ha))
      (.cut _ (r.eqFormula eq) d ((mapPairProof eq hEq φ r).weaken (by
        intro a ha
        rcases List.mem_cons.mp ha with ha|ha
        · exact List.mem_cons.mpr (Or.inr (List.mem_append.mpr (Or.inr
            (List.mem_map.mpr ⟨_,(hr r List.mem_cons_self).2,ha.symm⟩))))
        · rcases List.mem_cons.mp ha with ha|ha
          · exact List.mem_cons.mpr (Or.inr (List.mem_append.mpr (Or.inr
              (List.mem_map.mpr ⟨_,(hr r List.mem_cons_self).1,ha.symm⟩))))
          · exact List.mem_cons.mpr (Or.inl (List.mem_singleton.mp ha)))))

def mapOpenAxiom {B : Bank} {truth : Nat→List Nat→Bool} {Γ : Sequent}
    (eq : Nat) (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y) (φ : Nat→Formula)
    (h : OpenAxValid truth Γ) :
    StandardProof B truth (Γ.map (Formula.mapRows φ)) :=
  mapDischargePairs eq hEq φ (rowPairs Γ) (fun _ hr=>rowPairsSound hr)
    ((equalizedClause eq hEq h).weaken (by
      intro a ha
      rcases List.mem_append.mp ha with ha|ha
      · have hm := arithmeticPartSound ha
        exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨a,hm.1,by cases a <;> simp_all [Formula.arithmeticLiteral,Formula.mapRows]⟩))
      · exact List.mem_append.mpr (Or.inl ha)))

theorem Formula.mapRowsFree (φ : Nat→Formula) (hφ : ∀ i,∀ n∈(φ i).free,n=0)
    (A : Formula) {v : Nat} (h : v∈(A.mapRows φ).free) : v∈A.free := by
  induction A generalizing v with
  | arith => exact h
  | row i t b =>
    have hv : v∈((φ i).at t).free := by cases b <;> simpa [Formula.mapRows,Formula.free_neg] using h
    obtain ⟨n,hn,ht⟩ := (φ i).free_subst (argSub t) hv
    have he := hφ i n hn
    subst n
    exact ht
  | conj a b ia ib | disj a b ia ib =>
    rcases List.mem_append.mp h with h|h
    · exact List.mem_append.mpr (Or.inl (ia h))
    · exact List.mem_append.mpr (Or.inr (ib h))
  | all a ia | ex a ia => exact mem_bindFree.mpr (ia (mem_bindFree.mp h))

structure SourceRowMap (B C : Bank) (truth : Nat→List Nat→Bool) where
  φ : Nat→Formula
  unary : ∀ i,∀ n∈(φ i).free,n=0
  eqSymbol : Nat
  eqParity : ∀ x y,truth eqSymbol [x,y]=true ↔ x=y
  closure : ∀ i t, i<B.operators.length → StandardProof C truth
    [(.row i t true : Formula).mapRows φ,((B.operator i).at t).neg.mapRows φ]
  least : ∀ i F t, i<B.operators.length → Option (StandardProof C truth
    ([.row i t false,B.closureFailure i F,F.at t].map (Formula.mapRows φ)))

/-- Transform actual finite ordinary source proof data under a
simultaneous unary row interpretation. The only optional case is an
inductive leastness instance: the caller supplies its source proof
(or deliberately does not admit that row's leastness). -/
def StandardProof.mapRows {B C : Bank} {truth : Nat→List Nat→Bool}
    (M : SourceRowMap B C truth) {Γ : Sequent} (d : StandardProof B truth Γ) :
    Option (StandardProof C truth (Γ.map (Formula.mapRows M.φ))) :=
  match d with
  | .identity A => some (by
    simp only [List.map_cons,List.map_nil,Formula.mapRowsNeg]
    exact .identity (A.mapRows M.φ))
  | .arithmetic s xs b h => some (.arithmetic s xs b h)
  | .arithmeticClause Γ hall h => some (by
    have he : Γ.map (Formula.mapRows M.φ)=Γ := by
      calc
        Γ.map (Formula.mapRows M.φ)=Γ.map id := by
          apply List.map_congr_left
          intro a ha
          have hh := hall a ha
          cases a <;> simp_all [Formula.arithmeticLiteral,Formula.mapRows]
        _=Γ := List.map_id _
    rw [he]
    exact .arithmeticClause Γ hall h)
  | .openAxiom _ _ h => some (mapOpenAxiom M.eqSymbol M.eqParity M.φ h)
  | .weaken h d => do
    let q ← d.mapRows M
    pure (q.weaken (by
      intro a ha
      obtain ⟨v,hv,he⟩:=List.mem_map.mp ha
      exact List.mem_map.mpr ⟨v,h v hv,he⟩))
  | .conj Γ A D d e => do
    let q ← d.mapRows M
    let r ← e.mapRows M
    pure (.conj _ (A.mapRows M.φ) (D.mapRows M.φ) q r)
  | .disj Γ A D right d => do
    let q ← d.mapRows M
    pure (.disj _ (A.mapRows M.φ) (D.mapRows M.φ) right (by cases right <;> exact q))
  | .all Γ A d => do
    let q ← d.mapRows M
    pure (.all _ (A.mapRows M.φ) (by
      simp only [List.map_cons] at q
      rw [←MapRowsContextRename M.φ M.unary] at q
      exact q))
  | .ex Γ A t d => do
    let q ← d.mapRows M
    pure (.ex _ (A.mapRows M.φ) t (by
      simp only [List.map_cons] at q
      rw [Formula.mapRowsAt M.φ M.unary]
      exact q))
  | .cut Γ A d e => do
    let q ← d.mapRows M
    let r ← e.mapRows M
    pure (.cut _ (A.mapRows M.φ) q (by simpa only [List.map_cons,Formula.mapRowsNeg] using r))
  | .closure Γ i t hi d => do
    let q ← d.mapRows M
    pure (by
      let A := ((B.operator i).at t).mapRows M.φ
      let P := (Formula.row i t true).mapRows M.φ
      let Δ := Γ.map (Formula.mapRows M.φ)
      change StandardProof C truth (P::Δ)
      apply StandardProof.cut (P::Δ) A
      · exact .weaken (by simp [Sequent.Sub,A,Δ] <;> grind) q
      · have r := M.closure i t hi
        rw [Formula.mapRowsNeg] at r
        exact .weaken (by simp [Sequent.Sub,A,P] <;> grind) r)
  | .ind F t => some (by
    simp only [List.map_cons,List.map_nil,Formula.mapRowsNeg,
      ←Formula.mapRowsAt M.φ M.unary]
    rw [Formula.mapRowsInductionFailure M.φ M.unary]
    exact .ind (F.mapRows M.φ) t)
  | .least i F t hi => M.least i F t hi

/-- Structural certificate that all leastness leaves are among
the rows admitted by a source interpretation. -/
def StandardProof.leastAllowed {B : Bank} {truth : Nat→List Nat→Bool}
    (allow : Nat→Bool) {Γ : Sequent} : StandardProof B truth Γ → Bool
  | .identity _ | .arithmetic _ _ _ _ | .arithmeticClause _ _ _ | .openAxiom _ _ _ | .ind _ _ => true
  | .weaken _ d | .all _ _ d | .ex _ _ _ d | .disj _ _ _ _ d | .closure _ _ _ _ d => d.leastAllowed allow
  | .conj _ _ _ d e | .cut _ _ d e => d.leastAllowed allow && e.leastAllowed allow
  | .least i _ _ _ => allow i

theorem StandardProof.mapRowsSome {B C : Bank} {truth : Nat→List Nat→Bool}
    (M : SourceRowMap B C truth) (allow : Nat→Bool)
    (hL : ∀ i F t (hi : i<B.operators.length),allow i=true→(M.least i F t hi).isSome=true)
    {Γ : Sequent} (d : StandardProof B truth Γ) (hd : d.leastAllowed allow=true) :
    (d.mapRows M).isSome=true := by
  induction d with
  | identity | arithmetic | arithmeticClause | openAxiom | ind => rfl
  | least i F t hi => exact hL i F t hi hd
  | weaken h d ih | all _ _ d ih | ex _ _ _ d ih | disj _ _ _ _ d ih | closure _ _ _ _ d ih =>
    have h := ih hd
    cases e : d.mapRows M with
    | none => rw [e] at h; contradiction
    | some q => simp [StandardProof.mapRows,e,Option.isSome]
  | conj _ _ _ d e id ie | cut _ _ d e id ie =>
    have h : d.leastAllowed allow=true ∧ e.leastAllowed allow=true := by simpa [StandardProof.leastAllowed] using hd
    have hd := id h.1
    have he := ie h.2
    cases e₁ : d.mapRows M with
    | none => rw [e₁] at hd; contradiction
    | some q =>
      cases e₂ : e.mapRows M with
      | none => rw [e₂] at he; contradiction
      | some r => simp [StandardProof.mapRows,e₁,e₂,Option.isSome]

#print axioms StandardProof.mapRowsSome
#print axioms StandardProof.mapRows
#print axioms Formula.mapRowsFree
#print axioms mapOpenAxiom
end ParameterFreeReaders.Buchholz.ID
