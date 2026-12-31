import PRAL2BridgeMathlib436.LiteralFixedSyntaxModel
import PRAL2BridgeMathlib436.LiteralCompleteSoundness

/-! Literal arithmetic absoluteness at a fixed first-order formula: its
coded satisfaction is equivalent to the ambient arithmetic relation
formed by evaluating the same term codes and numeric quantifiers. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.CodedOmega.Literal.L2Transfer
open L2Logic.L2 L2Logic.ACA0.Context L2Logic.Arithmetized PALogic.Spec.PA PALogic.PAControls PALogic.PRRepresentation Aperture.Bridge Aperture.Code LogicCommon.Hilbert
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open scoped Aperture.PRA.Packed
open ModelArithmetic
variable {T : L2.Form→Prop} {Γ : List L2.Form}

def fixedCode {m : Nat} (p : PALogic.Spec.PA.Form) : PR m:=constant (formCode (ofPA p))
def fixedTermCode {m : Nat} (t : PALogic.Spec.PA.Term) : PR m:=constant (termCode t)

def arithmeticRead : {m : Nat}→PALogic.Spec.PA.Form→PR m→Relation m
  | _,.eq t u,a => .check (atomTest 0 a (fixedTermCode t) (fixedTermCode u))
  | _,.lt t u,a => .check (atomTest 1 a (fixedTermCode t) (fixedTermCode u))
  | _,.imp p q,a => .imp (arithmeticRead p a) (arithmeticRead q a)
  | _,.neg p,a => .neg (arithmeticRead p a)
  | _,.all x p,a => .all (arithmeticRead p (quantA 5 a (constant x)))

theorem fixedCodeValid {m : Nat} (p : PALogic.Spec.PA.Form) (ts : Fin m→Term) :
    D T Γ ((formValid (fixedCode p)).compile ts) := by
  apply (graphFromModelEquality (formValidProgram (fixedCode p)) (constant 1) ?_ ts (.num 1)).mpr
  · exact graphCompIntro .succ (fun _=>.zero) ts (fun _=>.zero) _ (fun _=>eqRefl _) (eqRefl _)
  · intro M _ _ xs
    rw [constE]
    apply (formValidModel _ _).mpr
    rw [fixedCode,constE]
    exact fixedFormValid _

theorem fixedTermCodeValid {m : Nat} (p : PALogic.Spec.PA.Term) (ts : Fin m→Term) :
    D T Γ ((termValid (fixedTermCode p)).compile ts) := by
  apply (graphFromModelEquality (termValidProgram (fixedTermCode p)) (constant 1) ?_ ts (.num 1)).mpr
  · exact graphCompIntro .succ (fun _=>.zero) ts (fun _=>.zero) _ (fun _=>eqRefl _) (eqRefl _)
  · intro M _ _ xs
    rw [constE]
    apply (termValidModel _ _).mpr
    rw [fixedTermCode,constE]
    exact fixedTermValid _

theorem satCodeCongr {m : Nat} (S : Nat) (p q a b : PR m) (ts : Fin m→Term)
    (law:∀ (M : Type) [Ops M] [Model M],∀ xs : Fin m→M,eval p xs=eval q xs) :
    D T Γ ((satCode S p a b).compile ts) ↔ D T Γ ((satCode S q a b).compile ts) :=
  satConditionalEq S (constant 1) p q a b ts
    (graphCompIntro .succ (fun _=>.zero) ts (fun _=>.zero) _ (fun _=>eqRefl _) (eqRefl _))
    (fun M _ _ xs _=>law M xs)

theorem fixedEqSat {m : Nat} (S : Nat) (t u : PALogic.Spec.PA.Term) (a b : PR m) (ts : Fin m→Term) :
    D T Γ ((satCode S (fixedCode (.eq t u)) a b).compile ts) ↔
    D T Γ ((satCode S (code2 0 (fixedTermCode t) (fixedTermCode u)) a b).compile ts) := by
  apply satCodeCongr
  intro M _ _ xs
  simp only [fixedCode,fixedTermCode,constE,ofPA,formCode,litCodeTwo,code2Model]

theorem fixedLtSat {m : Nat} (S : Nat) (t u : PALogic.Spec.PA.Term) (a b : PR m) (ts : Fin m→Term) :
    D T Γ ((satCode S (fixedCode (.lt t u)) a b).compile ts) ↔
    D T Γ ((satCode S (code2 1 (fixedTermCode t) (fixedTermCode u)) a b).compile ts) := by
  apply satCodeCongr
  intro M _ _ xs
  simp only [fixedCode,fixedTermCode,constE,ofPA,formCode,litCodeTwo,code2Model]

theorem fixedImpSat {m : Nat} (S : Nat) (p q : PALogic.Spec.PA.Form) (a b : PR m) (ts : Fin m→Term) :
    D T Γ ((satCode S (fixedCode (.imp p q)) a b).compile ts) ↔
    D T Γ ((satCode S (code2 3 (fixedCode p) (fixedCode q)) a b).compile ts) := by
  apply satCodeCongr
  intro M _ _ xs
  simp only [fixedCode,constE,ofPA,formCode,litCodeTwo,code2Model]

theorem fixedNegSat {m : Nat} (S : Nat) (p : PALogic.Spec.PA.Form) (a b : PR m) (ts : Fin m→Term) :
    D T Γ ((satCode S (fixedCode (.neg p)) a b).compile ts) ↔
    D T Γ ((satCode S (code1 4 (fixedCode p)) a b).compile ts) := by
  apply satCodeCongr
  intro M _ _ xs
  simp only [fixedCode,constE,ofPA,formCode,litCodeOne,code1Model]

theorem fixedAllSat {m : Nat} (S x : Nat) (p : PALogic.Spec.PA.Form) (a b : PR m) (ts : Fin m→Term) :
    D T Γ ((satCode S (fixedCode (.all x p)) a b).compile ts) ↔
    D T Γ ((satCode S (code2 5 (constant x) (fixedCode p)) a b).compile ts) := by
  apply satCodeCongr
  intro M _ _ xs
  simp only [fixedCode,constE,ofPA,formCode,litCodeTwo,code2Model]

theorem shiftedFixedCode {m : Nat} (p : PALogic.Spec.PA.Form) : shifted (fixedCode p : PR m)=fixedCode p := by
  unfold shifted fixedCode
  generalize formCode (ofPA p)=c
  induction c with
  | zero=>rfl
  | succ c ih=>simp [constant,inc,composeInputOne,ih]

theorem fixedArithmeticRead {R S : Nat} (p : PALogic.Spec.PA.Form) :
    ∀ {m : Nat} {Γ : List L2.Form},InstanceRules T Γ R S→
      ∀ (a b : PR m) (ts : Fin m→Term),
      D T Γ ((satCode S (fixedCode p) a b).compile ts) ↔ D T Γ ((arithmeticRead p a).compile ts) := by
  induction p with
  | eq t u=>
    intro m Γ h a b ts
    exact (fixedEqSat S t u a b ts).trans (computedAtomTruth h 0 (Or.inl rfl) a b _ _ ts (fixedTermCodeValid t ts) (fixedTermCodeValid u ts))
  | lt t u=>
    intro m Γ h a b ts
    exact (fixedLtSat S t u a b ts).trans (computedAtomTruth h 1 (Or.inr rfl) a b _ _ ts (fixedTermCodeValid t ts) (fixedTermCodeValid u ts))
  | imp p q ip iq=>
    intro m Γ h a b ts
    constructor
    · intro d
      apply introImp
      let Δ:=Γ++[(arithmeticRead p a).compile ts]
      have E:∀ f∈Γ,f∈Δ:=fun f hf=>List.mem_append_left _ hf
      have e:D T Δ ((satCode S (fixedCode p) a b).compile ts):=(ip (h.weaken E) a b ts).mpr (hyp (List.mem_append_right _ (List.mem_singleton_self _)))
      have d':D T Δ ((satCode S (code2 3 (fixedCode p) (fixedCode q)) a b).compile ts):=weaken ((fixedImpSat S p q a b ts).mp d) E
      exact (iq (h.weaken E) a b ts).mp (computedMP (h.weaken E) _ _ a b ts (fixedCodeValid p ts) (fixedCodeValid q ts) d' e)
    · intro d
      apply (fixedImpSat S p q a b ts).mpr
      apply computedImpIntro h _ _ a b ts (fixedCodeValid p ts) (fixedCodeValid q ts)
      apply introImp
      let Δ:=Γ++[(satCode S (fixedCode p) a b).compile ts]
      have E:∀ f∈Γ,f∈Δ:=fun f hf=>List.mem_append_left _ hf
      have e:D T Δ ((arithmeticRead p a).compile ts):=(ip (h.weaken E) a b ts).mp (hyp (List.mem_append_right _ (List.mem_singleton_self _)))
      exact (iq (h.weaken E) a b ts).mpr (mp (weaken d E) e)
  | neg p ih=>
    intro m Γ h a b ts
    apply (fixedNegSat S p a b ts).trans
    apply (computedNeg h _ a b ts (fixedCodeValid p ts)).trans
    let P:=(satCode S (fixedCode p) a b).compile ts
    let Q:=(arithmeticRead p a).compile ts
    have toProof:D T Γ (.imp P Q):=introImp ((ih (h.weaken (fun f hf=>List.mem_append_left _ hf)) a b ts).mp (hyp (List.mem_append_right _ (List.mem_singleton_self _))))
    have from':D T Γ (.imp Q P):=introImp ((ih (h.weaken (fun f hf=>List.mem_append_left _ hf)) a b ts).mpr (hyp (List.mem_append_right _ (List.mem_singleton_self _))))
    let H:=under T Γ
    exact ⟨fun d=>mp (H.contrapos from') d,fun d=>mp (H.contrapos toProof) d⟩
  | all x p ih=>
    intro m Γ h a b ts
    apply (fixedAllSat S x p a b ts).trans
    apply (computedQuantTruth h 5 (Or.inl rfl) a b (constant x) (fixedCode p) ts (fixedCodeValid p ts)).trans
    constructor
    · intro d
      apply Relation.allCompileIntroFresh (arithmeticRead p (quantA 5 a (constant x))) ts []
      intro v _ _ _
      let us : Fin (m+1)→Term:=Fin.cases (.var v) ts
      have q:=Relation.allCompileElim (quantBody S 5 a b (constant x) (fixedCode p)) ts (.var v) d
      have q':D T Γ ((satCode S (fixedCode p) (quantA 5 a (constant x)) (quantB 5 b (constant x))).compile us):=by
        change D T Γ ((satCode S (shifted (fixedCode p)) (quantA 5 a (constant x)) (quantB 5 b (constant x))).compile us) at q
        rwa [shiftedFixedCode] at q
      exact (ih h _ _ us).mp q'
    · intro d
      apply Relation.allCompileIntroFresh (quantBody S 5 a b (constant x) (fixedCode p)) ts []
      intro v _ _ _
      let us : Fin (m+1)→Term:=Fin.cases (.var v) ts
      have q:=Relation.allCompileElim (arithmeticRead p (quantA 5 a (constant x))) ts (.var v) d
      have q':D T Γ ((satCode S (fixedCode p) (quantA 5 a (constant x)) (quantB 5 b (constant x))).compile us):=(ih h _ _ us).mpr q
      change D T Γ ((satCode S (shifted (fixedCode p)) (quantA 5 a (constant x)) (quantB 5 b (constant x))).compile us)
      rwa [shiftedFixedCode]

#print axioms fixedArithmeticRead
end L2Logic.CodedOmega.Literal.L2Transfer
