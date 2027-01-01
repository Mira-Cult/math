import OrdinalAnalysisAdaptersBuchholzPi11Proof436.LiteralRowLeast
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open Aperture.Bridge
open L2Logic.Arithmetized L2Logic.L2 L2Logic.ACA0.Context LogicCommon.Hilbert

def HasSupport (T : L2Form→Prop) (base Γ : List L2Form) : Prop :=
  ∀ F∈base,Deriv T Γ F

def RelativeSequent (T : L2Form→Prop) (p : PR 2) (op : PR 3) (base : List L2Form) (Δ : Sequent) : Prop :=
  ∀ {n : Nat} (ts : Fin n→PATerm) (Γ : List L2Form), HasSupport T base Γ →
    (∀ A∈Δ,Deriv T Γ (.neg (litFormula p op ts A))) → Deriv T Γ Form.bot

variable {T : L2Form→Prop} {p : PR 2} {op : PR 3}
variable {Γ base : List L2Form} {n : Nat} {ts : Fin n→PATerm}

theorem supportExtend (h : HasSupport T base Γ) (F : L2Form) : HasSupport T base (Γ++[F]) :=
  fun A hA=>weaken (h A hA) (fun _ hf=>List.mem_append_left _ hf)

theorem relativePositive {Δ : Sequent} {A : Formula} (d : RelativeSequent T p op base (A::Δ))
    (hs : HasSupport T base Γ) (h : ∀ B∈Δ,Deriv T Γ (.neg (litFormula p op ts B))) :
    Deriv T Γ (litFormula p op ts A) := by
  apply fromFalse
  apply d ts _ (supportExtend hs _)
  intro B hB
  rcases List.mem_cons.mp hB with rfl|hB
  · exact hyp (by simp)
  · exact literalSequentExtend h _ B hB

theorem relativeIdentity (A : Formula) : RelativeSequent T p op base [A,A.neg] :=
  fun ts Γ _ h=>literalIdentity A ts Γ h

theorem relativeConj {Δ : Sequent} {A B : Formula}
    (d : RelativeSequent T p op base (A::Δ)) (e : RelativeSequent T p op base (B::Δ)) :
    RelativeSequent T p op base (.conj A B::Δ) := by
  intro n ts Γ hs h
  have tail : ∀ F∈Δ,Deriv T Γ (.neg (litFormula p op ts F)) :=
    fun F hF=>h F (List.mem_cons_of_mem _ hF)
  exact literalBot ((under T Γ).and_intro (relativePositive d hs tail) (relativePositive e hs tail)) (h (.conj A B) (by simp))

theorem relativeDisj {Δ : Sequent} {A B : Formula} (r : Bool)
    (d : RelativeSequent T p op base ((if r then B else A)::Δ)) :
    RelativeSequent T p op base (.disj A B::Δ) := by
  intro n ts Γ hs h
  apply d ts Γ hs
  intro F hF
  rcases List.mem_cons.mp hF with rfl|hF
  · cases r
    · exact mp ((under T Γ).contrapos (litDisjLeft (litFormula p op ts A) (litFormula p op ts B))) (h (.disj A B) (by simp))
    · exact mp ((under T Γ).contrapos (litDisjRight (litFormula p op ts A) (litFormula p op ts B))) (h (.disj A B) (by simp))
  · exact h F (List.mem_cons_of_mem _ hF)

theorem relativeAll {Δ : Sequent} {A : Formula}
    (d : RelativeSequent T p op base (A::Δ.map (Formula.rename Nat.succ))) :
    RelativeSequent T p op base (.all A::Δ) := by
  intro n ts Γ hs h
  have all : Deriv T Γ (litFormula p op ts (.all A)) := by
    apply Relation.allCompileIntroFresh (nnfRelation p op A (n+1)) ts []
    intro y _ _ _
    apply relativePositive d hs
    intro F hF
    obtain ⟨B,hB,rfl⟩:=List.mem_map.mp hF
    exact (nnfShift (T:=T) p op B ts (.var y)).neg.mp (h B (List.mem_cons_of_mem _ hB))
  exact literalBot all (h _ (by simp))

theorem relativeEx {Δ : Sequent} {A : Formula} (v : NTerm)
    (d : RelativeSequent T p op base (A.at v::Δ)) :
    RelativeSequent T p op base (.ex A::Δ) := by
  intro n ts Γ hs h
  apply d ts Γ hs
  intro F hF
  rcases List.mem_cons.mp hF with rfl|hF
  · have all : Deriv T Γ ((Relation.all (.neg (nnfRelation p op A (n+1)))).compile ts) :=
      (FormEquiv.doubleNeg _).mp (h (.ex A) (by simp))
    have hd:=Relation.allCompileElim (.neg (nnfRelation p op A (n+1))) ts (ntermAt ts v) all
    exact (nnfAt (T:=T) p op A ts v).neg.mp hd
  · exact h F (List.mem_cons_of_mem _ hF)

theorem relativeCut {Δ : Sequent} {A : Formula}
    (d : RelativeSequent T p op base (A::Δ)) (e : RelativeSequent T p op base (A.neg::Δ)) :
    RelativeSequent T p op base Δ := by
  intro n ts Γ hs h
  have a:=relativePositive d hs h
  have b:=relativePositive e hs h
  exact literalBot a ((nnfNeg (T:=T) p op A n ts).mp b)

structure RelativeRows (T : L2Form→Prop) (p : PR 2) (op : PR 3) (base : List L2Form) (B : Bank) : Prop where
  closure : ∀ i (_hi : i<B.operators.length) (t : NTerm),
    RelativeSequent T p op base [((B.operator i).at t).neg,.row i t true]
  least : ∀ i (_hi : i<B.operators.length) (F : Formula) (t : NTerm),
    RelativeSequent T p op base [.row i t false,B.closureFailure i F,F.at t]

theorem relativeClosure {B : Bank}
    (rows : RelativeRows T p op base B) (i : Nat) (hi : i<B.operators.length) (t : NTerm) (Δ : Sequent)
    (d : RelativeSequent T p op base ((B.operator i).at t::Δ)) :
    RelativeSequent T p op base (.row i t true::Δ) := by
  intro n ts Γ hs h
  have a:=relativePositive d hs (fun F hF=>h F (List.mem_cons_of_mem _ hF))
  apply rows.closure i hi t ts Γ hs
  intro F hF
  rcases List.mem_cons.mp hF with rfl|hF
  · exact (nnfNeg (T:=T) p op ((B.operator i).at t) n ts).neg.mpr ((FormEquiv.doubleNeg _).mpr a)
  · have he : F=.row i t true:=by simpa using hF
    subst F
    exact h _ (by simp)

theorem relativeStandardProof {B : Bank} {truth : Nat→List Nat→Bool} {Δ : Sequent}
    (d : StandardProof B truth Δ) (rows : RelativeRows T p op base B)
    (atoms : ∀ A∈d.atomicRoster,RelativeSequent T p op base A) :
    RelativeSequent T p op base Δ := by
  induction d with
  | identity A=>exact relativeIdentity A
  | arithmetic s args b _=>exact atoms _ (by simp [StandardProof.atomicRoster])
  | arithmeticClause Δ _ _=>exact atoms _ (by simp [StandardProof.atomicRoster])
  | openAxiom Δ _ _=>exact atoms _ (by simp [StandardProof.atomicRoster])
  | weaken h d ih=>
    intro n ts Γ hs ha
    apply ih atoms ts Γ hs
    exact fun F hF=>ha F (h F hF)
  | conj Δ A B d e id ie=>
    apply relativeConj
    · exact id (fun S hS=>atoms S (by simp [StandardProof.atomicRoster,hS]))
    · exact ie (fun S hS=>atoms S (by simp [StandardProof.atomicRoster,hS]))
  | disj Δ A B r d ih=>exact relativeDisj r (ih atoms)
  | all Δ A d ih=>exact relativeAll (ih atoms)
  | ex Δ A t d ih=>exact relativeEx t (ih atoms)
  | cut Δ A d e id ie=>
    apply relativeCut
    · exact id (fun S hS=>atoms S (by simp [StandardProof.atomicRoster,hS]))
    · exact ie (fun S hS=>atoms S (by simp [StandardProof.atomicRoster,hS]))
  | closure Δ i t hi d ih=>exact relativeClosure rows i hi t Δ (ih atoms)
  | ind F t=>exact fun ts Γ _ h=>literalInduction p op F t ts Γ h
  | least i F t hi=>exact rows.least i hi F t

theorem relativeTopProof {B : Bank} {truth : Nat→List Nat→Bool}
    (d : StandardProof B truth [.row 0 (.num 0) true])
    (rows : RelativeRows T p op base B) (atoms : ∀ A∈d.atomicRoster,RelativeSequent T p op base A) :
    Deriv T base (.mem .zero 0) := by
  let ts : Fin 0→PATerm:=Fin.elim0
  have h : Deriv T base (litFormula p op ts (.row 0 (.num 0) true)) :=
    relativePositive (relativeStandardProof d rows atoms) (fun _ h=>hyp h) (by simp)
  exact (rowAtomReadback (T:=T) (Γ:=base) ts 0 (.num 0)).mp h

#print axioms relativeStandardProof
#print axioms relativeTopProof
end ParameterFreeReaders.Buchholz.ID.Candidates
