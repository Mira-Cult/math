import OrdinalAnalysisAdaptersClosedOpeningReader436.OpenProgressModelLaws
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.UniformHenkin.Seed
variable {V : Type} {B : Bank} {truth : V→Nat→List Nat→Bool}
variable (s : Seed B truth) (eq : Nat)
variable (hEq : ∀ v x y,truth v eq [x,y]=true ↔ x=y)
noncomputable section
open Classical

def argLookup (xs : List NTerm) (i : Nat) : NTerm := xs[i]?.getD (.num 0)
def atomTemplate (sym n : Nat) (b : Bool) : Formula :=
  .arith sym (List.ofFn (fun i : Fin n=>.var i.val)) b

theorem atomTemplateRead (sym : Nat) (xs : List NTerm) (b : Bool) :
    (atomTemplate sym xs.length b).subst (argLookup xs)=.arith sym xs b := by
  simp only [atomTemplate,Formula.subst,List.map_ofFn]
  apply congrArg (fun ts=>Formula.arith sym ts b)
  calc
    _ = List.ofFn (fun i : Fin xs.length=>xs[i]) := congrArg List.ofFn (by
      funext i
      change argLookup xs i.val=xs[i]
      simp [argLookup])
    _ = xs := List.ofFn_getElem

include hEq in
theorem hasArithCongr (sym : Nat) (xs ys : List NTerm) (b : Bool)
    (hlen : xs.length=ys.length)
    (he : ∀ i (h : i<xs.length),s.equal eq (xs.get ⟨i,h⟩) (ys.get ⟨i,hlen ▸ h⟩)) :
    s.Has (.arith sym xs b)↔s.Has (.arith sym ys b) := by
  rw [←atomTemplateRead sym xs b,←atomTemplateRead sym ys b,←hlen]
  apply s.hasSubstCongr eq hEq
  intro n _
  by_cases hn : n<xs.length
  · have hn' : n<ys.length := hlen ▸ hn
    simpa [argLookup,List.getElem?_eq_getElem hn,List.getElem?_eq_getElem hn'] using he n hn
  · have hn' : ¬n<ys.length := by rwa [←hlen]
    have hx : xs[n]?=none := List.getElem?_eq_none (by omega)
    have hy : ys[n]?=none := List.getElem?_eq_none (by omega)
    simp only [argLookup,hx,hy,Option.getD_none]
    exact s.equalRefl eq hEq _

def arithRel (sym : Nat) (xs : List (s.Carrier eq hEq)) : Prop :=
  s.Has (.arith sym (xs.map (s.representative eq hEq)) true)

theorem arithRelMk (sym : Nat) (xs : List NTerm) :
    s.arithRel eq hEq sym (xs.map (s.mkTerm eq hEq))↔s.Has (.arith sym xs true) := by
  unfold arithRel
  apply s.hasArithCongr eq hEq
  case hlen => simp
  case he =>
    intro i hi
    apply (s.mkTermEq eq hEq _ _).mp
    simpa only [List.get_eq_getElem,List.getElem_map] using
      (s.representativeExact eq hEq (s.mkTerm eq hEq (xs.get ⟨i,by simpa using hi⟩)))

def rowRel (i : Nat) (x : s.Carrier eq hEq) : Prop :=
  s.Has (.row i (s.representative eq hEq x) true)

theorem rowRelMk (i : Nat) (t : NTerm) :
    s.rowRel eq hEq i (s.mkTerm eq hEq t)↔s.Has (.row i t true) := by
  let u:=s.representative eq hEq (s.mkTerm eq hEq t)
  have e : s.equal eq u t :=
    (s.mkTermEq eq hEq _ _).mp (s.representativeExact eq hEq _)
  constructor
  · intro h
    exact s.hasTransport eq hEq (.row i (.var 0) true) u t e h
  · intro h
    exact s.hasTransport eq hEq (.row i (.var 0) true) t u (s.equalSymm eq hEq e) h

theorem evalArith (sym : Nat) (xs : List NTerm) (ρ : Nat→s.Carrier eq hEq) :
    s.Eval eq hEq (.arith sym xs true) ρ↔
      s.arithRel eq hEq sym (xs.map (fun t=>s.termValue eq hEq t ρ)) := by
  unfold Eval termValue
  simp only [Formula.subst]
  simpa only [List.map_map,Function.comp_def] using
    (s.arithRelMk eq hEq sym (xs.map (NTerm.subst (s.envTerms eq hEq ρ)))).symm

theorem evalArithNeg (sym : Nat) (xs : List NTerm) (ρ : Nat→s.Carrier eq hEq) :
    s.Eval eq hEq (.arith sym xs false) ρ↔
      ¬s.arithRel eq hEq sym (xs.map (fun t=>s.termValue eq hEq t ρ)) := by
  change s.Eval eq hEq (Formula.arith sym xs true).neg ρ↔_
  rw [s.evalNeg,s.evalArith]

theorem evalRow (i : Nat) (t : NTerm) (ρ : Nat→s.Carrier eq hEq) :
    s.Eval eq hEq (.row i t true) ρ↔s.rowRel eq hEq i (s.termValue eq hEq t ρ) := by
  unfold Eval termValue
  simp only [Formula.subst,s.rowRelMk]

theorem evalRowNeg (i : Nat) (t : NTerm) (ρ : Nat→s.Carrier eq hEq) :
    s.Eval eq hEq (.row i t false) ρ↔¬s.rowRel eq hEq i (s.termValue eq hEq t ρ) := by
  change s.Eval eq hEq (Formula.row i t true).neg ρ↔_
  rw [s.evalNeg,s.evalRow]

theorem arithEq (x y : s.Carrier eq hEq) :
    s.arithRel eq hEq eq [x,y]↔x=y := by
  unfold arithRel
  simp only [List.map_cons,List.map_nil]
  change s.equal eq (s.representative eq hEq x) (s.representative eq hEq y)↔x=y
  rw [←s.mkTermEq,s.representativeExact,s.representativeExact]

/-- Each standard arithmetic literal clause valid at every parameter
valuation is satisfied by the actual quotient term model. -/
theorem evalArithmeticClause (Γ : Sequent) (hall : ∀ p∈Γ,p.arithmeticLiteral)
    (h : ∀ v env,∃ sym args b,Formula.arith sym args b∈Γ ∧ truth v sym (args.map (NTerm.eval env))=b)
    (ρ : Nat→s.Carrier eq hEq) : ∃ p∈Γ,s.Eval eq hEq p ρ :=
  s.evalSequent eq hEq Γ (UniformInitial.ofParametric s.valuation
    (ParametricProof.arithmeticClause Γ hall h)) ρ

#print axioms evalArith
#print axioms arithEq
#print axioms evalArithmeticClause
end
end ParameterFreeReaders.Buchholz.ID.UniformHenkin.Seed
