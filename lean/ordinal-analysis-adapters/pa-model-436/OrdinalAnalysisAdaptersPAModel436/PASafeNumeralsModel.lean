import OrdinalAnalysisAdaptersPAModel436.PAVarsModel
import PRALogic.ModelAutomation.PackedInduction

/-! Exact arbitrary-model capture guards for numeral substitution and the
original induction axiom. The generated numeral syntax is an actual PR
term, not standard numeral substitution or external proof search. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
namespace PALogic.Spec.PA.NumericSyntax.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open Aperture.Bridge Aperture.Code
open PALogic.Spec.PA.Certificate.NumericalCheck
open scoped Aperture.PRA.Packed
attribute [local instance] Classical.propDecidable
variable {M : Type} [Ops M] [Aperture.PRA.Model M]
attribute [local irreducible] formHeightPR termHeightPR safePR varPR

private theorem uPos (a : M) : uHM a≠Z ↔ a≠Z := by unfold uHM;split <;> simp_all [Equations.nz]
private theorem bPos (a b : M) : bHM a b≠Z ↔ a≠Z ∧ b≠Z := by
  by_cases ha : a=Z <;> by_cases hb : b=Z <;> simp [bHM,ha,hb,Equations.nz]

private def safeTest : PR 2 := chooseZero (one formHeightPR (.proj 0)) (constant 1) (two safePR (.proj 0) (.proj 1))
private theorem safeTestExact (n u : M) : at2 safeTest n u=O ↔ at1 formHeightPR n≠Z → at2 safePR n u=O := by
  unfold at2 safeTest
  simp only [chooseE,oneE,twoE,Equations.proj,constE]
  change cond (at1 formHeightPR n) O (at2 safePR n u)=O ↔ at1 formHeightPR n≠Z → at2 safePR n u=O
  by_cases h : at1 formHeightPR n=Z
  · rw [h,condZ];simp
  · rw [condNZ h];simp [h]

/-- Capture safety for arbitrary valid model-formula codes whenever the
substituted term contains no variable except possibly the replaced one. -/
theorem safeSelf (x t n : M) (ht : ∀ y : M,y≠x → at2 varPR t y=Z) (hn : at1 formHeightPR n≠Z) :
    at2 safePR n (pairN x t)=O := by
  let u := pairN x t
  have main : ∀ n : M, at2 safeTest n u=O := by
    apply strongBool
    intro n ih
    apply (safeTestExact ..).mpr
    intro hn
    have prior : ∀ i, i<ₚ n → at1 formHeightPR i≠Z → at2 safePR i u=O := fun i hi => (safeTestExact ..).mp (ih i hi)
    let k := F n
    let a := G n
    let b := F a
    let c := G a
    have hp : pairN k a=n := decodePair _
    have hd : pairN b c=a := decodePair _
    by_cases h0 : k=Z
    · rw [←hp,h0,←hd]
      change at2 safePR (pairN (lit 0) (pairN b c)) u=O
      exact safeAtom 0 _ _ _ (Or.inl rfl)
    by_cases h1 : k=lit 1
    · rw [←hp,h1,←hd]
      exact safeAtom 1 _ _ _ (Or.inr rfl)
    by_cases h3 : k=lit 3
    · have hb : b<ₚ n := by rw [←hp,←hd];exact leTrans (leSucc (fstSmall _ _)) (rightStrict _ _ h0)
      have hc : c<ₚ n := by rw [←hp,←hd];exact leTrans (leSucc (sndSmall _ _)) (rightStrict _ _ h0)
      rw [←hp,h3,←hd,formImp] at hn
      obtain ⟨hbn,hcn⟩ := (bPos _ _).mp hn
      rw [←hp,h3,←hd,safeImp,prior b hb hbn,condNZ (show O≠(Z:M) from Equations.nz _),prior c hc hcn]
    by_cases h4 : k=lit 4
    · have ha : a<ₚ n := by rw [←hp];exact rightStrict _ _ h0
      rw [←hp,h4,formNeg] at hn
      rw [←hp,h4,safeNeg,prior a ha ((uPos _).mp hn)]
    by_cases h5 : k=lit 5
    · have hc : c<ₚ n := by rw [←hp,←hd];exact leTrans (leSucc (sndSmall _ _)) (rightStrict _ _ h0)
      rw [←hp,h5,←hd,formAll] at hn
      rw [←hp,h5,←hd]
      change at2 safePR (pairN (lit 5) (pairN b c)) (pairN x t)=O
      rw [safeAll]
      by_cases e : x=b
      · rw [ite_eq_left e];rfl
      · rw [ite_eq_right e,ht b (fun h=>e h.symm),condZ,condS,prior c hc ((uPos _).mp hn)]
    exact False.elim (hn (hp ▸ formOther k a h0 h1 h3 h4 h5))
  exact (safeTestExact ..).mp (main n) hn

/-- Actual primitive recursive raw numeral printing, outputting iterated
successor syntax in the original PA code (not a new numeral encoding). -/
def numeralRaw : PR 1 := .recN zero (succ (.proj 0))
def numeralCanonical : PR 1 := canonT (one numeralRaw (.proj 0))

theorem numeralRawZero : at1 numeralRaw (Z:M)=pairN (lit 1) Z := by
  unfold numeralRaw at1
  rw [Equations.recZ,zero,tagged,pairE,constE,Equations.zero]

theorem numeralRawSucc (n : M) : at1 numeralRaw (S n)=pairN (lit 2) (at1 numeralRaw n) := by
  unfold numeralRaw at1
  rw [Equations.recS,succ,tagged,pairE,constE,Equations.proj];rfl

theorem numeralHeight (n : M) : at1 termHeightPR (at1 numeralRaw n)=S n := by
  apply Aperture.PRA.Model.induction (fun n=>at1 termHeightPR (at1 numeralRaw n)=S n) (by pra_matrix)
  · rw [numeralRawZero]
    exact termZero
  · intro n ih
    rw [numeralRawSucc,termSucc,ih,uHM,ite_eq_right (Equations.nz _)]

theorem numeralNoVar (n y : M) : at2 varPR (at1 numeralRaw n) y=Z := by
  apply Aperture.PRA.Model.induction (fun n=>at2 varPR (at1 numeralRaw n) y=Z) (by pra_matrix)
  · rw [numeralRawZero,varZero]
  · intro n ih;rw [numeralRawSucc,varSucc,ih]

theorem numeralValid (n : M) : VTerm (at1 numeralCanonical n) := by
  unfold numeralCanonical at1
  rw [canonTE,canonTValid,oneE,Equations.proj]
  change at1 termHeightPR (at1 numeralRaw n)≠Z
  rw [numeralHeight];exact Equations.nz _

theorem safeNumeral (x n p : M) (hp : at1 formHeightPR p≠Z) : at2 safePR p (pairN x (at1 numeralRaw n))=O :=
  safeSelf x _ _ (fun y _=>numeralNoVar n y) hp

theorem safeSuccVar (x p : M) (hp : at1 formHeightPR p≠Z) : at2 safePR p (pairN x (pairN (lit 2) (pairN Z x)))=O := by
  apply safeSelf _ _ _ _ hp
  intro y hy
  rw [varSucc,varVar,ite_eq_right hy]

theorem numeralRawExact (n : Nat) : unary numeralRaw n=PALogic.Spec.PA.NumericSyntax.termCode (PALogic.Spec.PA.Term.num n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (succ (.proj 0) : PR 2).eval (cons (unary numeralRaw n) (cons n Fin.elim0)) = _
    rw [succ,tagged,runPair,runConstant]
    change Aperture.Batch.encode 2 (unary numeralRaw n) = _
    rw [ih]
    rfl

theorem numeralCanonicalExact (n : Nat) : unary numeralCanonical n=encodeTerm (PALogic.Spec.PA.Term.num n) := by
  unfold unary numeralCanonical canonT
  rw [runPair,runOne,runOne]
  change Aperture.Batch.encode (unary termHeightPR (unary numeralRaw n)) (unary numeralRaw n) = _
  rw [numeralRawExact,termHeightExact]
  rfl

#print axioms numeralCanonicalExact
#print axioms safeSelf
#print axioms numeralValid
#print axioms safeSuccVar
end PALogic.Spec.PA.NumericSyntax.Model
