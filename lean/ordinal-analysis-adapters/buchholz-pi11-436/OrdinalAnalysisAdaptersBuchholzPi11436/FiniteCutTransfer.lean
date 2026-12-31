import OrdinalAnalysisAdaptersBuchholzPi11436.TraceTransfer
import OrdinalAnalysisAdaptersBuchholzPi11436.EqualityLeaves
import OrdinalAnalysisAdaptersBuchholzPi11436.NatLeaves
import ParameterFreeReadersCoding.TraceInventory

/-! Exact finite proof transfer with a finite, explicit residual roster
of literal arithmetic obligations. All logical and accessibility-row
leaves are handled by the verified object calculus; arbitrary true
universal arithmetic statements are NOT treated as derivable. -/
set_option autoImplicit false
namespace ParameterFreeReaders.ObjectID.Named
open L2Logic.L2 L2Logic.ACA0.Context L2Logic.Pi11CA0.Accessibility
open Aperture.Bridge

variable {A : AtomFamily} {m : Nat} {T : F→Prop} {e : E} {Δ : List F}

def LeavesOn (A : AtomFamily) (T : F→Prop) (e : E) (Δ : List F)
    (ls : List (Sigma (TraceAxiom m))) : Prop :=
  ∀ p (a : TraceAxiom m p), (⟨p,a⟩ : Sigma (TraceAxiom m))∈ls →
    ∀ P,Tr A e p P→D T Δ P

/-- Exact finite roster transport; unlike all-axiom soundness this
quantifies only over the leaves actually present in the given trace. -/
theorem traceDerivesOn {p : Formula} (d : ProofTrace m p) {P : F}
    (ge : good e) (leaf : LeavesOn A T e Δ d.leaves) (hP : Tr A e p P) :
    D T Δ P := by
  refine @ProofTrace.rec m
    (fun p d=>LeavesOn A T e Δ d.leaves→∀ P,Tr A e p P→D T Δ P)
    (fun Γ d=>LeavesOn A T e Δ d.leaves→∀ Δ0,TrCtx A e Γ Δ0→∀ P∈Δ0,D T Δ P)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ p d leaf P hP
  · intro p a leaf P hP
    exact leaf _ a (by simp [ProofTrace.leaves]) _ hP
  · intro Γ p d roster ih leaf P hP
    obtain ⟨Δ0,hΓ⟩:=existsCtx A e Γ
    have a := translate d.proof ge hΓ hP T
    exact LogicCommon.Hilbert.Context.applyClose (L2Logic.ACA0.Context.hilbert T)
      (lift a) (ih leaf Δ0 hΓ)
  · intro p d _ leaf P hP
    exact lift (translate d ge .nil hP T)
  · intro p q f a ih jh leaf Q hQ
    obtain ⟨P0,hP0⟩:=existsTr A e p
    exact mp (ih (fun p b hb=>leaf p b (List.mem_append_left _ hb)) _ (.imp hP0 hQ))
      (jh (fun p b hb=>leaf p b (List.mem_append_right _ hb)) _ hP0)
  · intro p q he d ih leaf P hP
    subst q
    exact ih leaf _ hP
  · intro leaf Δ0 h
    cases h
    simp
  · intro p Γ d ds ih jh leaf Δ0 hΓ P hP
    cases hΓ with
    | cons hp hΓ =>
      rcases List.mem_cons.mp hP with rfl|hP
      · exact ih (fun p b hb=>leaf p b (List.mem_append_left _ hb)) _ hp
      · exact jh (fun p b hb=>leaf p b (List.mem_append_right _ hb)) _ hΓ _ hP

/-- This is a concrete recognizer of the remaining nonlogical arithmetic
instances, not a claim that all true matrices are provable. -/
def residual {m : Nat} (a : ExtendedIDAxiom prefixSignature m) : Bool :=
  match a with
  | .id _ _ | .equality _ _ => false
  | .universal p _ _ _ _ => !(decide (p=natZeroStatement ∨ p=natSuccSplitStatement))
  | .witnessed _ _ _ _ | .skolem _ _ _ _ => true

def residualLeaves {m p} (d : ProofTrace m p) : List (ExtendedIDAxiom prefixSignature m) :=
  d.numericLeaves.filter residual

def actualOther : PR 2 := prefixOtherPR
def actualAtoms : AtomFamily := buchholzAtoms actualOther

def actualBank (m : Nat) : List F := (namedBank actualOther m).map rowSpec

private theorem rowInBank {m i : Nat} (h : i<m) :
    rowSpec (namedRow actualOther i)∈actualBank m := by
  apply List.mem_map.mpr
  refine ⟨namedRow actualOther i,?_ ,rfl⟩
  apply List.mem_map.mpr
  exact ⟨i,List.mem_range.mpr h,rfl⟩

/-- A residual arithmetic instance is supplied with an actual closed
literal Π¹₁-CA₀ proof of the canonical formula, not a semantic
truth witness. -/
def ResidualProofs {m p} (d : ProofTrace m p) : Prop :=
  ∀ a∈residualLeaves d,L2Logic.Pi11CA0.Derives
    (canonical actualAtoms [] [] a.formula)

private theorem residualDerives {m p} {d : ProofTrace m p}
    (h : ResidualProofs d) (a : ExtendedIDAxiom prefixSignature m)
    (ha : a∈d.numericLeaves) (hr : residual a=true)
    {P : F} (hP : Tr actualAtoms [] a.formula P) : D PiT (actualBank m) P := by
  have hm : a∈residualLeaves d := List.mem_filter.mpr ⟨ha,hr⟩
  have ht := (canonicalSpec actualAtoms [] [] a.formula (by simp)).1
  exact mp (lift (ht.implies (by simp [good]) hP PiT)) (lift (h a hm))

private theorem idLeaves {m : Nat} (a : IDAxiom) (ha : a.admitted m) {P : F}
    (h : Tr actualAtoms [] a.formula P) : D PiT (actualBank m) P := by
  cases a with
  | closure i => exact closureLeaf _ i (rowInBank ha) h
  | leastness i Q => exact leastnessLeaf _ i Q (rowInBank ha.1) h
  | induction Q => exact lift (inductionLeafBase _ PiT Q (by simp [good]) h)
  | dne Q => exact lift (dneLeafBase PiT Q (by simp [good]) h)
  | exfalso Q =>
    cases h with
    | imp hb hq =>
      cases hb
      apply lift
      apply introImp (Γ:=[])
      have hb : D PiT [.neg (.eq .zero .zero)] (.neg (.eq .zero .zero)) := hyp (by simp)
      exact mp (mp ((under PiT _).ex_falso _ _) hb) (eqRefl _)

theorem finiteTraceDerives {m p} (d : ProofTrace m p) (h : ResidualProofs d)
    {P} (hP : Tr actualAtoms [] p P) : D PiT (actualBank m) P := by
  apply traceDerivesOn d (by simp [good]) _ hP
  intro q a ha Q hQ
  cases a with
  | «arithmetic» a =>
    have ha' : a∈d.numericLeaves := List.mem_filterMap.mpr ⟨⟨_,TraceAxiom.arithmetic a⟩,ha,rfl⟩
    by_cases hr : residual a=true
    · exact residualDerives h a ha' hr hQ
    · cases a with
      | id a haId => exact idLeaves a haId hQ
      | equality p hp => exact lift (equalityLeaf _ PiT p (by simp [good]) hQ)
      | universal p hq hc harith ht =>
        by_cases hz : p=natZeroStatement
        · subst p
          exact lift (natZeroLeaf _ PiT hQ)
        · have hs : p=natSuccSplitStatement := by simpa [residual,hz] using hr
          subst p
          exact lift (natSuccSplitLeaf _ PiT (by simp [good]) hQ)
      | witnessed p hc harith W => contradiction
      | skolem p hc harith W => contradiction
  | dne n Q => exact lift (dneLeaf PiT n Q (by simp [good]) hQ)
  | eqTransport n P k i j v w orient =>
    exact lift (eqTransportLeaf _ PiT n P k i j v w orient (by simp [good]) hQ)
  | inductionClose n Q => exact lift (inductionLeaf _ PiT n Q (by simp [good]) hQ)
  | rowClosure i hi => exact closureLeaf _ i (rowInBank hi) hQ
  | rowLeastness i hi Q => exact leastnessLeaf _ i Q (rowInBank hi) hQ

/-- The exact remaining proof obligation is the finite list of
nonlogical arithmetic trace leaves. When these are supplied, all
temporary accessibility-row witnesses are discharged in the object
calculus, so the conclusion has no row axioms. -/
theorem finiteTraceDischarge {m p} (d : ProofTrace m p) (h : ResidualProofs d)
    {P} (hP : Tr actualAtoms [] p P)
    (fresh : ∀ i<m,i+1∉P.freeSetVars) : L2Logic.Pi11CA0.Derives P := by
  apply dischargeBank [] (namedBank actualOther m) P (namedBankFresh _ _) _
    (finiteTraceDerives d h hP)
  intro r hr
  obtain ⟨i,hi,rfl⟩:=List.mem_map.mp hr
  exact fresh i (List.mem_range.mp hi)

def OnlyRow (j : Nat) : Formula→Prop
  | .atom i _=>i<4 ∨ i=rowSymbol j
  | .bot=>True
  | .imp p q=>OnlyRow j p ∧ OnlyRow j q
  | .all p=>OnlyRow j p

private theorem onlyRename (j : Nat) (p : Formula) (r : Nat→Nat) :
    OnlyRow j p→OnlyRow j (p.rename r) := by
  induction p generalizing r <;> simp_all [OnlyRow,Formula.rename]

private theorem onlyConj {j : Nat} {p q : Formula} :
    OnlyRow j p→OnlyRow j q→OnlyRow j (p.conj q) := by
  simp [Formula.conj,Formula.neg,OnlyRow]
  exact And.intro

theorem Tr.onlySet {other : PR 2} {e p P} (h : Tr (buchholzAtoms other) e p P)
    (j : Nat) (ho : OnlyRow j p) :
    ∀ X∈P.freeSetVars,X=j+1 := by
  induction h with
  | atom =>
    intro X hX
    obtain ⟨k,hi,hj⟩:=atomSetName _ _ _ X hX
    change _<4 ∨ _=rowSymbol j at ho
    unfold rowSymbol at ho
    omega
  | bot => simp [Form.freeSetVars]
  | imp a b ih jh =>
    intro X hX
    rcases List.mem_append.mp hX with hX|hX
    · exact ih ho.1 X hX
    · exact jh ho.2 X hX
  | all a b c ih => exact ih ho

def cutClaim (m k : Nat) : Formula :=
  transfinite (finiteCutFormula m k) orderTemplate (rowAtom m (.var 0))

theorem cutClaimOnly (m k : Nat) : OnlyRow m (cutClaim m k) := by
  have hm : OnlyRow m (finiteCutFormula m k) :=
    onlyConj (by left; decide) (by left; decide)
  have hl : OnlyRow m orderTemplate := by left; decide
  have hq : OnlyRow m (rowAtom m (.var 0)) := by right; rfl
  have hmy := onlyRename m _ (liftRen Nat.succ) hm
  have hqy := onlyRename m _ (liftRen Nat.succ) hq
  exact ⟨⟨hm,⟨⟨hl,hmy,hqy⟩,hq⟩⟩,hm,hq⟩

def cutFormula (m k : Nat) : F :=
  .all1 (m+1) (canonical actualAtoms [] [] (cutClaim m k))

/-- This is the full object-level fixed-cut transfinite-induction
formula with the external subset variable universally quantified.
Exactly the residual arithmetic formulas of the actual materialized
trace remain as proof obligations. -/
theorem cutFormulaOfResidual (m k : Nat) (hm : 0<m)
    (h : ResidualProofs (finiteCutProofTrace m k hm (rowAtom m (.var 0)))) :
    L2Logic.Pi11CA0.Derives (cutFormula m k) := by
  have ht := (canonicalSpec actualAtoms [] [] (cutClaim m k) (by simp)).1
  apply L2Logic.ACA0.Derives.gen1
  exact finiteTraceDischarge (finiteCutProofTrace m k hm (rowAtom m (.var 0))) h ht
    (by
      intro i hi hX
      have he := ht.onlySet m (cutClaimOnly m k) _ hX
      omega)

def cutResidual (m k : Nat) (hm : 0<m) : List (ExtendedIDAxiom prefixSignature m) :=
  residualLeaves (finiteCutProofTrace m k hm (rowAtom m (.var 0)))

#print axioms cutFormulaOfResidual
#print axioms finiteTraceDerives
#print axioms finiteTraceDischarge
end ParameterFreeReaders.ObjectID.Named
