import SourceProofTransport.Lazy.StockLazyUnifiedWitnessForkFund

set_option warningAsError true

namespace StockLazyUnifiedFront.ScopeCredit
open Z3Source RichGentzen RichGentzen.Signed RichGentzen.Internal StockIndexedCutTree
open StockTheoryLeafEnvelope (Root)
open StockLogicalInput23 (GuardRequest)
open StockLazyShellLocal (Handle)
open StockLazyLogicalPlan (prepare SealedHead GuardAperture)
open StockCanonicalArc (Hop)
open StockCanonicalArcAll (WitnessWanted specializes)
open StockLazyUnifiedPreparation StockIndexedQuantifierRoster
open StockLazyUnifiedCell StockLazyUnifiedCommand

inductive WitnessOriginal : Pf → Tm → Pf → Prop where
  | allL (s : SortTy) (a : Fm) (t : Tm) (p : Pf) : WitnessOriginal (.allL s a t p) t p
  | exR (s : SortTy) (a : Fm) (t : Tm) (p : Pf) : WitnessOriginal (.exR s a t p) t p

theorem WitnessOriginal.requires {rule p : Pf} {t : Tm} (h : WitnessOriginal rule t p) :
    requiresRecipe rule = true := by cases h <;> rfl

def witnessSyntax (W : WitnessWanted) (t : Tm) (p : Pf) : Prop :=
  W.body.reads.length = 4 ∧ W.body.arc.formArc.arm = 0 ∧
    W.body.authoredChild = p ∧ W.guardQuery.witness = t

theorem witness_syntax {R : Root} {k : Nat} {F : Frame} (hk : 1 < k)
    (u : Handle R k F) {t : Tm} {p : Pf} (h : WitnessOriginal u.source.cursor.proof t p) :
    ∃ W : WitnessWanted, WitnessRoster u W ∧ witnessSyntax W t p := by
  generalize e : u.source.cursor.proof = src at h
  cases h with
  | allL s a t p =>
    obtain ⟨W,picked⟩ := picked_allL u e
    refine ⟨W,allWitnessRoster u hk e W picked,?_⟩
    have check := u.source.checked
    unfold WitnessPick at picked
    rw [e] at check picked
    obtain ⟨_,L,D,parent,child⟩ := StockIndexedAuthoredWitness.allInput check
    rw [parent] at check
    unfold specializes at picked
    rw [check] at picked
    dsimp [Bind.bind,Option.bind] at picked
    rw [child] at picked
    dsimp [Bind.bind,Option.bind,Pure.pure] at picked
    cases Option.some.inj picked
    exact ⟨rfl,rfl,rfl,rfl⟩
  | exR s a t p =>
    obtain ⟨W,picked⟩ := picked_exR u e
    refine ⟨W,exWitnessRoster u hk e W picked,?_⟩
    have check := u.source.checked
    unfold WitnessPick at picked
    rw [e] at check picked
    obtain ⟨_,L,D,parent,child⟩ := StockIndexedAuthoredWitness.exInput check
    rw [parent] at check
    unfold specializes at picked
    rw [check] at picked
    dsimp [Bind.bind,Option.bind] at picked
    rw [child] at picked
    dsimp [Bind.bind,Option.bind,Pure.pure] at picked
    cases Option.some.inj picked
    exact ⟨rfl,rfl,rfl,rfl⟩

/-- The original witness compiler does not take a material proof.
Its distinct guard field is structurally issued and mounted at its own
same-source aperture; the body is the original separate child. -/
theorem authored_witness_split {R : Root} {k : Nat} {C F : Frame} (hk : 1 < k)
    (u : Handle R k F) {t : Tm} {p : Pf} (h : WitnessOriginal u.source.cursor.proof t p)
    (g : Env (Code R k) k C F) :
    ∃ (W : WitnessWanted) (book : SealedHead R k F u)
      (gate : GuardAperture R k F u book) (code : Code R k F) (i : Instr (Code R k) k F),
      prepare u = some book ∧ book.arcs = [W.body] ∧
      book.guardAperture = some gate ∧ gate.source = W.guardQuery ∧
      fromPlan book = some code ∧ generatedHead code = some (.rule i) ∧ witnessSyntax W t p ∧
      next hk (.exec (.authored u) g) = .act (.go (exec i g)) := by
  obtain ⟨W,roster,selectedSyntax⟩ := witness_syntax hk u h
  obtain ⟨hs,piece,split,typed⟩ := roster.guardProof
  obtain ⟨book,actual,arcs,issuer⟩ := prepareTotal u roster.picked
    (by intro q mq; have eq := List.mem_singleton.mp mq; rw [eq]; exact roster.geometry.body)
  obtain ⟨gate,openGate,steps,request⟩ :=
    guardTotal u book W.body W.guardQuery arcs issuer hs piece typed
  obtain ⟨code,i,done,first⟩ :=
    sealedGuardHead book W.body arcs W.guardQuery issuer gate openGate (steps.symm ▸ split)
  have released : selectPlan u = some (.rule i) := by
    simp [selectPlan,actual,done,first,Option.bind_eq_bind]
  exact ⟨W,book,gate,code,i,actual,arcs,openGate,request,done,first,selectedSyntax,
    selectedGo hk u g h.requires i released⟩

#print axioms authored_witness_split
end StockLazyUnifiedFront.ScopeCredit

