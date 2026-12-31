import ParameterFreeReaders.BuchholzIDLogicalCompiler

namespace ParameterFreeReaders.Buchholz.ID

/-- The ordinary finite one-sided calculus with context-sharing rules,
unrestricted cut polarity, and the standard induction, closure and
leastness axiom instances. Weakening is explicit. Eigenvariables are
de Bruijn binders with the old context shifted. -/
inductive StandardProof (B : Bank) (truth : Nat → List Nat → Bool) : Sequent → Type where
  | identity (A : Formula) : StandardProof B truth [A,A.neg]
  | arithmetic (s : Nat) (args : List NTerm) (b : Bool)
      (h : ∀ env, truth s (args.map (NTerm.eval env))=b) :
      StandardProof B truth [.arith s args b]
  | arithmeticClause (Γ : Sequent) (hall : ∀ p∈Γ,p.arithmeticLiteral)
      (h : ∀ env, ∃ s args b, Formula.arith s args b∈Γ ∧ truth s (args.map (NTerm.eval env))=b) :
      StandardProof B truth Γ
  | openAxiom (Γ : Sequent) (hall : ∀ p∈Γ,p.rank=0) (h : OpenAxValid truth Γ) :
      StandardProof B truth Γ
  | weaken {Γ Δ} (h : Γ.Sub Δ) : StandardProof B truth Γ → StandardProof B truth Δ
  | conj (Γ : Sequent) (A D : Formula) :
      StandardProof B truth (A::Γ) → StandardProof B truth (D::Γ) →
      StandardProof B truth (.conj A D::Γ)
  | disj (Γ : Sequent) (A D : Formula) (right : Bool) :
      StandardProof B truth ((if right then D else A)::Γ) →
      StandardProof B truth (.disj A D::Γ)
  | all (Γ : Sequent) (A : Formula) :
      StandardProof B truth (A::Γ.map (Formula.rename Nat.succ)) →
      StandardProof B truth (.all A::Γ)
  | ex (Γ : Sequent) (A : Formula) (t : NTerm) :
      StandardProof B truth (A.at t::Γ) → StandardProof B truth (.ex A::Γ)
  | cut (Γ : Sequent) (C : Formula) :
      StandardProof B truth (C::Γ) → StandardProof B truth (C.neg::Γ) →
      StandardProof B truth Γ
  | closure (Γ : Sequent) (i : Nat) (t : NTerm) (hi : i<B.operators.length) :
      StandardProof B truth ((B.operator i).at t::Γ) →
      StandardProof B truth (.row i t true::Γ)
  | ind (F : Formula) (t : NTerm) :
      StandardProof B truth [(F.at (.num 0)).neg,F.inductionFailure,F.at t]
  | least (i : Nat) (F : Formula) (t : NTerm) (hi : i<B.operators.length) :
      StandardProof B truth [.row i t false,B.closureFailure i F,F.at t]

def Proof.orientedCut (C : Formula) (x y : Proof) : Proof :=
  if C.swapCut then .R C.neg y x else .R C x y

theorem Formula.notSwapCutValid (C : Formula) (h : C.swapCut=false) :
    C.complexCut ∨ C.arithmeticLiteral := by simpa [Formula.orientCut,h] using C.orientCutValid

theorem Formula.swapCutValid (C : Formula) (h : C.swapCut=true) :
    C.neg.complexCut ∨ C.neg.arithmeticLiteral := by simpa [Formula.orientCut,h] using C.orientCutValid

/-- Concrete translation, not an existential or completeness argument.
The plateaus and degree bounds apply to the actual returned proof. -/
def StandardProof.compile {B : Bank} {truth : Nat → List Nat → Bool} {Γ : Sequent} :
    StandardProof B truth Γ → Proof
  | .identity A => Proof.identity A
  | .arithmetic s args b _ => .ax [.arith s args b]
  | .arithmeticClause Γ _ _ => .ax Γ
  | .openAxiom Γ _ _ => .ax Γ
  | .weaken _ p => p.compile
  | .conj _ A D x y => .conj A D x.compile y.compile
  | .disj _ A D r p => .disj A D r p.compile
  | .all _ A p => .all A p.compile
  | .ex _ A t p => .ex A t p.compile
  | .cut _ C x y => Proof.orientedCut C x.compile y.compile
  | .closure _ i t _ p => .closure i t p.compile
  | .ind F t => .ind F t
  | .least i F t _ => .least i F t

theorem Sequent.eliminateMinor {Γ Δ : Sequent} {p : Formula}
    (h : Δ.Sub (p::Γ)) : (Δ.remove [p]).Sub Γ := by
  intro a ha
  obtain ⟨ha,hn⟩ := mem_remove.mp ha
  rcases List.mem_cons.mp (h a ha) with he|ha
  · subst a; exact False.elim (hn (List.mem_singleton.mpr rfl))
  · exact ha

theorem StandardProof.compileInitial {B : Bank} {truth : Nat → List Nat → Bool}
    {Γ : Sequent} (d : StandardProof B truth Γ) : d.compile.initial := by
  induction d with
  | identity => exact Proof.identityInitial _
  | cut Γ C x y ix iy =>
    unfold StandardProof.compile Proof.orientedCut
    split
    · exact ⟨iy,ix⟩
    · exact ⟨ix,iy⟩
  | _ => simp [StandardProof.compile,Proof.initial, *]

theorem StandardProof.compileGrade {B : Bank} {truth : Nat → List Nat → Bool}
    {Γ : Sequent} (d : StandardProof B truth Γ) : d.compile.grade≤B.operators.length := by
  induction d with
  | identity => rw [compile,Proof.identityGrade]; exact Nat.zero_le _
  | arithmetic | arithmeticClause | openAxiom | ind => exact Nat.zero_le _
  | least i F t hi => exact hi
  | conj Γ A D x y ix iy =>
    change max x.compile.grade y.compile.grade≤B.operators.length
    omega
  | cut Γ C x y ix iy =>
    unfold StandardProof.compile Proof.orientedCut
    split <;> simp [Proof.grade] <;> omega
  | _ => assumption

theorem Formula.renameShiftFresh (p : Formula) : 0∉(p.rename Nat.succ).free := by
  intro h
  obtain ⟨n,_,he⟩ := p.free_rename Nat.succ h
  omega

theorem Formula.renameShiftDrop (p : Formula) : (p.rename Nat.succ).rename dropRen=p := by
  rw [Formula.rename_comp]
  have he : dropRen ∘ Nat.succ=id := by funext n; rfl
  rw [he,Formula.rename_id]

/-- Validity and exact end-sequent inclusion of the ordinary finite
derivation translated to the source variant. Arbitrary proof
weakening is represented by inclusion rather than wasted nodes. -/
theorem StandardProof.compileCorrect {B : Bank} {truth : Nat → List Nat → Bool}
    {Γ : Sequent} (d : StandardProof B truth Γ) :
    LogicalValid B truth d.compile ∧ (d.compile.sequent B).Sub Γ := by
  induction d with
  | identity A => exact ⟨Proof.identityLogical B truth A,Proof.identitySequent B A⟩
  | arithmetic s args b h => exact ⟨ClosedAxValid.toOpen (Or.inr (fun env=>⟨s,args,b,by simp,h env⟩)),Sequent.sub_refl _⟩
  | arithmeticClause Γ hall h => exact ⟨ClosedAxValid.toOpen (Or.inr h),Sequent.sub_refl _⟩
  | openAxiom Γ hall h => exact ⟨h,Sequent.sub_refl _⟩
  | weaken h d ih => exact ⟨ih.1,Sequent.sub_trans ih.2 h⟩
  | conj Γ A D x y ix iy =>
    refine ⟨⟨ix.1,iy.1⟩,?_⟩
    intro p hp
    rcases List.mem_cons.mp hp with hp|hp
    · exact List.mem_cons.mpr (Or.inl hp)
    · exact List.mem_cons.mpr (Or.inr (Sequent.sub_append
        (Sequent.eliminateMinor ix.2) (Sequent.eliminateMinor iy.2) p hp))
  | disj Γ A D right d ih =>
    refine ⟨ih.1,?_⟩
    intro p hp
    rcases List.mem_cons.mp hp with hp|hp
    · exact List.mem_cons.mpr (Or.inl hp)
    · exact List.mem_cons.mpr (Or.inr (Sequent.eliminateMinor ih.2 p hp))
  | all Γ A d ih =>
    refine ⟨⟨d.compileInitial,ih.1,?_⟩,?_⟩
    · intro hs
      obtain ⟨p,hp,hv⟩ := List.mem_flatMap.mp hs
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp (Sequent.eliminateMinor ih.2 p hp)
      exact q.renameShiftFresh hv
    · intro p hp
      rcases List.mem_cons.mp hp with hp|hp
      · exact List.mem_cons.mpr (Or.inl hp)
      · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
        obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (Sequent.eliminateMinor ih.2 q hq)
        rw [Formula.renameShiftDrop]
        exact List.mem_cons.mpr (Or.inr ha)
  | ex Γ A t d ih =>
    refine ⟨ih.1,?_⟩
    intro p hp
    rcases List.mem_cons.mp hp with hp|hp
    · exact List.mem_cons.mpr (Or.inl hp)
    · exact List.mem_cons.mpr (Or.inr (Sequent.eliminateMinor ih.2 p hp))
  | cut Γ C x y ix iy =>
    unfold StandardProof.compile Proof.orientedCut
    split
    · rename_i h
      refine ⟨⟨C.swapCutValid h,iy.1,ix.1⟩,?_⟩
      change ((y.compile.sequent B).remove [C.neg]++(x.compile.sequent B).remove [C.neg.neg]).Sub Γ
      rw [Formula.neg_neg]
      exact Sequent.sub_append (Sequent.eliminateMinor iy.2) (Sequent.eliminateMinor ix.2)
    · rename_i h
      have hc : C.swapCut=false := by cases he : C.swapCut <;> simp_all
      exact ⟨⟨C.notSwapCutValid hc,ix.1,iy.1⟩,Sequent.sub_append
        (Sequent.eliminateMinor ix.2) (Sequent.eliminateMinor iy.2)⟩
  | closure Γ i t hi d ih =>
    refine ⟨⟨hi,ih.1⟩,?_⟩
    intro p hp
    rcases List.mem_cons.mp hp with hp|hp
    · exact List.mem_cons.mpr (Or.inl hp)
    · exact List.mem_cons.mpr (Or.inr (Sequent.eliminateMinor ih.2 p hp))
  | ind F t => exact ⟨trivial,Sequent.sub_refl _⟩
  | least i F t hi => exact ⟨hi,Sequent.sub_refl _⟩

/-- Close all remaining hidden numerical parameters by the literal
numeral zero. A closed conclusion is unchanged, so this is a proof
compiler for the usual closed-sequent formulation. -/
def StandardProof.compileClosed {B : Bank} {truth : Nat → List Nat → Bool}
    {Γ : Sequent} (d : StandardProof B truth Γ) : Proof :=
  d.compile.subst (fun _=>.num 0)

theorem StandardProof.compileClosedCorrect {B : Bank} (hB : B.scoped) {truth : Nat → List Nat → Bool}
    {Γ : Sequent} (d : StandardProof B truth Γ) (hΓ : ∀ p∈Γ,p.free=[]) :
    d.compileClosed.initial ∧ d.compileClosed.closed ∧
      LogicalValid B truth d.compileClosed ∧ (d.compileClosed.sequent B).Sub Γ ∧
        d.compileClosed.grade≤B.operators.length := by
  have h := d.compileCorrect
  obtain ⟨hv,hs⟩ := Proof.initialLogicalSubst B hB truth d.compile d.compileInitial h.1 (fun _=>.num 0)
  refine ⟨d.compile.initialSubst _ d.compileInitial,?_,hv,?_,?_⟩
  · apply List.eq_nil_iff_forall_not_mem.mpr
    intro v hv'
    obtain ⟨n,hn,hv'⟩ := Proof.freeSubst d.compile (fun _=>.num 0) hv'
    cases hv'
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp (hs p hp)
    have hm := h.2 q hq
    simpa [Formula.closed_subst _ _ (hΓ q hm)] using hm
  · unfold compileClosed
    rw [Proof.gradeSubst]
    exact d.compileGrade

/-- The ordinary (both-disjunct) one-sided rule is a derived rule of
the single-principal syntax. Both occurrences are removed rather than
choosing one of the two disjuncts logically. -/
def StandardProof.disjunction {B : Bank} {truth : Nat → List Nat → Bool}
    (Γ : Sequent) (A D : Formula) (h : StandardProof B truth (A::D::Γ)) :
    StandardProof B truth (.disj A D::Γ) :=
  let q := StandardProof.disj (D::Γ) A D false h
  let r := StandardProof.weaken (Δ:=D::Formula.disj A D::Γ)
    (fun p hp=>by
      simp only [List.mem_cons] at hp ⊢
      rcases hp with h|h|h
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr h)) q
  StandardProof.weaken (fun p hp=>by
    simp only [List.mem_cons] at hp ⊢
    rcases hp with h|h|h
    · exact Or.inl h
    · exact Or.inl h
    · exact Or.inr h)
    (StandardProof.disj (.disj A D::Γ) A D true r)

open ParameterFreeReaders.Buchholz

/-- Actual closed ordinary finite ID proof to normalized conventional
ordinal path compiler. The grade bound is the number of defining rows
(or one for an empty bank), determined uniformly from the source. -/
theorem StandardProof.compilePath {B : Bank} (hB : B.scoped) {truth : Nat → List Nat → Bool}
    {Γ : Sequent} (d : StandardProof B truth Γ) (hΓ : ∀ p∈Γ,p.free=[])
    (hpos : Γ.positive 0) (xs : List Nat) (q : Proof)
    (hp : ActualPath B truth (.D 0 (EIter d.compileClosed.degree d.compileClosed)) xs q) :
    ∃ t,(compileLegal B truth (B.operators.length+1) (by omega) d.compileClosed
        (d.compileClosedCorrect hB hΓ).1
        (Nat.le_trans (d.compileClosedCorrect hB hΓ).2.2.2.2 (Nat.le_succ _))).walk xs=some t ∧
      t.raw.proof=q ∧ LogicalIndex B truth 0 q ∧ Legal t.raw.term ∧
      LT t.raw.term (D 1 .zero) ∧ LT t.raw.term
        (D 0 (wrapIter (B.operators.length+1) d.compileClosed.degree
          (D (B.operators.length+1) (D (B.operators.length+1) (D (B.operators.length+1) .zero))))) := by
  have h := d.compileClosedCorrect hB hΓ
  exact compileLogicalPath B hB truth _ _ _ _ _ h.2.2.1 h.2.1 (Sequent.positive_sub hpos h.2.2.2.1) xs q hp

#print axioms StandardProof.compilePath
#print axioms StandardProof.compileCorrect
#print axioms StandardProof.compileClosedCorrect

end ParameterFreeReaders.Buchholz.ID
