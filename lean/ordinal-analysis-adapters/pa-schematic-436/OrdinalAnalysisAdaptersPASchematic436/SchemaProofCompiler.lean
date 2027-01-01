import OrdinalAnalysisAdaptersPASchematic436.SchemaNumericSyntax

/-! Literal PR code compiler for finite actual schematic PA proofs.
Every numerical source rule is replayed by its original checked PA
constructor; administrative second-order binders erase (one common
predicate). No comprehension or semantic truth leaf is included. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
namespace PALogic.Schematic.Numeric
open Aperture.PRA Aperture.PRA.Packed Aperture.Bridge Aperture.Code
open PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.Certificate.NumericalCheck.Model
open PALogic.Spec.PA.Certificate.NumericalCheck
open scoped Aperture.PRA.Packed
variable {M : Type} [Ops M] [Aperture.PRA.Model M]

theorem canonicalEq {a b : M} (ha : VForm a) (hb : VForm b) (he : G a=G b) :
    a=b := by
  rw [←decodePair a,←decodePair b,((vFormIff _).mp ha).1,((vFormIff _).mp hb).1,he]

theorem substCode (v : Fin 1→M) (h : VForm (v 0)) (p : Form) (x : Nat) (u : NTerm) :
    ev v (mkSubst (formula p) (shifted x) (term u)) = ev v (formula (p.subst0 x u)) := by
  apply canonicalEq (validSubst _ _ _ _ (formulaValid v h p) (termValid v u)) (formulaValid v h _)
  rw [rawSubst]
  exact formSubstitution v h p x u

theorem impCongr {p q p' q' : PR 1} {v : Fin 1→M} (h : ev v p=ev v p') (e : ev v q=ev v q') :
    ev v (mkImp p q)=ev v (mkImp p' q') := by
  change Aperture.PRA.eval (mkImp p q) v=Aperture.PRA.eval (mkImp p' q') v
  simp only [mkImp,canonFE,imp,binModel,rawModel,h,e]

theorem allCongr {x p p' : PR 1} {v : Fin 1→M} (h : ev v p=ev v p') :
    ev v (mkAll x p)=ev v (mkAll x p') := by
  change Aperture.PRA.eval (mkAll x p) v=Aperture.PRA.eval (mkAll x p') v
  simp only [mkAll,canonFE,all,binModel,rawModel,h]

theorem safeNZ (v : Fin 1→M) (h : VForm (v 0)) (p : Form) (x : Nat) (u : NTerm)
    (hs : L2Logic.L2.SafeSubst0 x u p) :
    at2 safePR (rawForm v p) (pairN (varName v x) (rawTerm v u))≠Z := by
  rw [formSafe v h p x u hs]
  exact Equations.nz _

def identityProof (p : PR 1) : PR 1 :=
  let q := mkImp p p
  let a := mkImp p (mkImp q p)
  let c := mkImp p q
  let b := mkImp c q
  mpProof c q
    (mpProof a b (k2Proof p q p) (k1Proof p q))
    (k1Proof p p)

theorem identityProofValid (p : PR 1) (v : Fin 1→M) (hp : VForm (ev v p)) :
    VProof (ev v (identityProof p)) (ev v (mkImp p p)) := by
  let q := mkImp p p
  let a := mkImp p (mkImp q p)
  let c := mkImp p q
  let b := mkImp c q
  have hq : VForm (ev v q) := validImp _ _ _ hp hp
  have hc : VForm (ev v c) := validImp _ _ _ hp hq
  have hb : VForm (ev v b) := validImp _ _ _ hc hq
  have h1 := k1ProofValid p q v hp hq
  have h2 := k2ProofValid p q p v hp hq hp
  have h3 : VProof (ev v (mpProof a b (k2Proof p q p) (k1Proof p q))) (ev v b) :=
    mpProofValid _ _ _ _ v h2 h1 hb
  exact mpProofValid c q _ _ v h3 (k1ProofValid p p v hp hp) hq

def axiomProof : {p : Form} → PALogic.Schematic.Axiom p → PR 1
  | _, .k1 p q => k1Proof (formula p) (formula q)
  | _, .k2 p q r => k2Proof (formula p) (formula q) (formula r)
  | _, .k3 p q => k3Proof (formula p) (formula q)
  | _, .all0Dist x p q => allDistProof (shifted x) (formula p) (formula q)
  | _, .all0Vacuous x p _ => allVacuousProof (shifted x) (formula p)
  | _, .all0Elim x t p _ => allElimProof (shifted x) (term t) (formula p)
  | _, .all1Dist X p q => identityProof (mkImp (formula p) (formula q))
  | _, .all1Vacuous X p _ => identityProof (formula p)
  | _, .all1Elim X Y p _ => identityProof (formula p)
  | _, .eqRefl t => eqReflProof (term t)
  | _, .eqSubst x t u p _ _ => eqSubstProof (shifted x) (term t) (term u) (formula p)
  | _, .pa1 t => pa1Proof (term t)
  | _, .pa2 t u => pa2Proof (term t) (term u)
  | _, .pa3 t => pa3Proof (term t)
  | _, .pa4 t u => pa4Proof (term t) (term u)
  | _, .pa5 t => pa5Proof (term t)
  | _, .pa6 t u => pa6Proof (term t) (term u)
  | _, .ltZero t => ltZeroProof (term t)
  | _, .ltSucc t u => ltSuccProof (term t) (term u)
  | _, .ind x p _ _ => indProof (shifted x) (formula p)

theorem axiomValid (v : Fin 1→M) (h : VForm (v 0)) {p : Form} (d : PALogic.Schematic.Axiom p) :
    VProof (ev v (axiomProof d)) (ev v (formula p)) := by
  cases d with
  | k1 p q => exact k1ProofValid _ _ _ (formulaValid v h _) (formulaValid v h _)
  | k2 p q r => exact k2ProofValid _ _ _ _ (formulaValid v h _) (formulaValid v h _) (formulaValid v h _)
  | k3 p q => exact k3ProofValid _ _ _ (formulaValid v h _) (formulaValid v h _)
  | all0Dist x p q => exact allDistProofValid _ _ _ _ (formulaValid v h _) (formulaValid v h _)
  | all0Vacuous x p hf => exact allVacuousProofValid _ _ _ (formulaValid v h _) (formFree v h p x hf)
  | all0Elim x t p hs =>
    have hh := allElimProofValid (shifted x) (term t) (formula p) v
      (termValid v t) (formulaValid v h p) (safeNZ v h p x t hs)
    have e := impCongr (v:=v) (p:=mkAll (shifted x) (formula p)) rfl (substCode v h p x t)
    exact e ▸ hh
  | all1Dist X p q =>
    exact identityProofValid _ _ (validImp _ _ _ (formulaValid v h p) (formulaValid v h q))
  | all1Vacuous X p hf => exact identityProofValid _ _ (formulaValid v h p)
  | all1Elim X Y p hs =>
    change VProof (ev v (identityProof (formula p))) (ev v (mkImp (formula p) (formula (p.subst1 X Y))))
    rw [setSubstitution]
    exact identityProofValid _ _ (formulaValid v h p)
  | eqRefl t => exact eqReflProofValid _ _ (termValid v _)
  | eqSubst x t u p ht hu =>
    have hh := eqSubstProofValid (shifted x) (term t) (term u) (formula p) v
      (termValid v t) (termValid v u) (formulaValid v h p) (safeNZ v h p x t ht) (safeNZ v h p x u hu)
    have e := impCongr (v:=v) (p:=mkEq (term t) (term u)) rfl
      (impCongr (substCode v h p x t) (substCode v h p x u))
    exact e ▸ hh
  | pa1 t => exact pa1ProofValid _ _ (termValid v _)
  | pa2 t u => exact pa2ProofValid _ _ _ (termValid v _) (termValid v _)
  | pa3 t => exact pa3ProofValid _ _ (termValid v _)
  | pa4 t u => exact pa4ProofValid _ _ _ (termValid v _) (termValid v _)
  | pa5 t => exact pa5ProofValid _ _ (termValid v _)
  | pa6 t u => exact pa6ProofValid _ _ _ (termValid v _) (termValid v _)
  | ltZero t => exact ltZeroProofValid _ _ (termValid v _)
  | ltSucc t u => exact ltSuccProofValid _ _ _ (termValid v _) (termValid v _)
  | ind x p h0 hs =>
    have a := safeNZ v h p x .zero h0
    have b := safeNZ v h p x (.succ (.var x)) hs
    rw [termRawZero] at a
    rw [termRawSucc,termRawVar] at b
    have hh := indProofValid (shifted x) (formula p) v (formulaValid v h p) a b
    have e := impCongr (v:=v) (substCode v h p x .zero)
      (impCongr (allCongr (x:=shifted x) (impCongr (p:=formula p) rfl
        (substCode v h p x (.succ (.var x))))) (q:=mkAll (shifted x) (formula p)) rfl)
    exact e ▸ hh

def proof : {p : Form} → PALogic.Schematic.Derives p → PR 1
  | _, .ax d => axiomProof d
  | _, @PALogic.Schematic.Derives.mp p q d e => mpProof (formula p) (formula q) (proof d) (proof e)
  | _, @PALogic.Schematic.Derives.gen0 x p d => genProof (shifted x) (formula p) (proof d)
  | _, .gen1 X d => proof d

theorem proofValid (v : Fin 1→M) (h : VForm (v 0)) {p : Form} (d : PALogic.Schematic.Derives p) :
    VProof (ev v (proof d)) (ev v (formula p)) := by
  induction d with
  | ax d => exact axiomValid _ h d
  | mp d e ih jh => exact mpProofValid _ _ _ _ v ih jh (formulaValid v h _)
  | gen0 x d ih => exact genProofValid _ _ _ v ih
  | gen1 X d ih => exact ih

theorem checkedInstance (p : Form) (d : PALogic.Schematic.Derives p) (a : M)
    (ha : VForm a) :
    at2 checkedPR (at1 (proof d) a) (at1 (formula p) a)=O :=
  proofValid (push a Fin.elim0) ha d

#print axioms axiomValid
#print axioms proofValid
#print axioms checkedInstance
end PALogic.Schematic.Numeric
