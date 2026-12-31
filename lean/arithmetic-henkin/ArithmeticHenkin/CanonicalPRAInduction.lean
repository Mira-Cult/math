import ArithmeticHenkin.CanonicalPRAFormulaTruth
import ArithmeticHenkin.DiagramQuantifiers
import ArithmeticHenkin.QFReification
import L2Logic.CodedSyntaxDecode

/-! Arithmetic induction for the actual translated PRA formulas in the
canonical numerical term quotient. Universal step closure uses actual
arithmetic Henkin witnesses; the induction axiom is the original ACA0
arithmetic-induction axiom applied to this translated formula. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.ACA0.ArithmeticHenkin
open L2Logic.L2 PALogic.Spec.PA PALogic.PAControls PALogic.PRRepresentation
open L2Logic.ACA0.Context LogicCommon.Hilbert Aperture.Bridge
open Aperture.PRA.Object (Tm Fm extend)
open Aperture.PRA (Ops Equations)
noncomputable section
variable {T : L2.Form→Prop} (Dg : LogicalDiagram T)
local instance : Ops (Number Dg) := numberOps Dg
local instance : Equations (Number Dg) := numberEquations Dg

theorem translateSubstHas (p : Fm) (ρ : Nat→Term) (x : Nat) (a : Term)
    (safe : SafeSubst0 x a (translate ρ p)) :
    Dg.Has ((translate ρ p).subst0 x a) ↔ Dg.Has (translate (fun i=>(ρ i).subst x a) p) := by
  let P:=translate ρ p
  let Q:=translate (fun i=>(ρ i).subst x a) p
  let R:=P.subst0 x a
  let used:=x::(a.vars++P.freeNumVars++boundNums P++Q.freeNumVars++boundNums Q++R.freeNumVars++boundNums R)
  let n:=freshVar used
  have f (v : Nat) (h : v∈used) : v<n := by unfold n freshVar;have :=le_maxVar h;omega
  have xn : x<n:=f x (by simp [used])
  have an : ∀ v∈a.vars,v<n:=fun v h=>f v (by simp [used,h])
  have hp : NamesBelow P n:=by intro v h;apply f;rcases List.mem_append.mp h with h|h <;> simp [used,h]
  have hq : NamesBelow Q n:=by intro v h;apply f;rcases List.mem_append.mp h with h|h <;> simp [used,h]
  have hr : NamesBelow R n:=by intro v h;apply f;rcases List.mem_append.mp h with h|h <;> simp [used,h]
  have eq : alphaNormalize R n=alphaNormalize Q n := by
    rw [alphaCommute P n x a xn an hp safe]
    exact translateSubstNorm p ρ x a n xn hp hq
  exact Dg.iffDerivation (fun Γ=>⟨alphaTransport hr hq eq,alphaTransport hq hr eq.symm⟩)

theorem safeSuccVar {x y : Nat} {p : L2.Form} (h : SafeSubst0 x (.var y) p) :
    SafeSubst0 x (.succ (.var y)) p := by
  induction p <;> simp_all [SafeSubst0,Term.vars]
  rename_i z p ih
  rcases h with h|⟨h,k⟩
  · exact .inl h
  · exact .inr ⟨h,ih k⟩

theorem termSubstChain (a : Term) (x y : Nat) :
    (a.subst x (.succ (.var x))).subst x (.var y)=a.subst x (.succ (.var y)) := by
  induction a with
  | var i=>by_cases h : i=x <;> simp [Term.subst,h]
  | zero=>rfl
  | succ a ih=>simp [Term.subst,ih]
  | add a b ia ib=>simp [Term.subst,ia,ib]
  | mul a b ia ib=>simp [Term.subst,ia,ib]

theorem formulaSubstChain (p : L2.Form) (x y : Nat) :
    (p.subst0 x (.succ (.var x))).subst0 x (.var y)=p.subst0 x (.succ (.var y)) := by
  induction p with
  | eq a b=>simp [L2.Form.subst0,termSubstChain]
  | lt a b=>simp [L2.Form.subst0,termSubstChain]
  | mem a X=>simp [L2.Form.subst0,termSubstChain]
  | imp p q ip iq=>simp [L2.Form.subst0,ip,iq]
  | neg p ih=>simp [L2.Form.subst0,ih]
  | all1 X p ih=>simp [L2.Form.subst0,ih]
  | all0 z p ih=>by_cases h : z=x <;> simp [L2.Form.subst0,h,ih]

theorem translateExtendSubst (p : Fm) (ρ : Nat→Term) (x : Nat) (a : Term)
    (h : ∀ i<p.bound,x∉(ρ i).vars) :
    translate (fun i=>(extend (.var x) ρ i).subst x a) p=translate (extend a ρ) p := by
  apply translateEnv
  intro i hi
  cases i with
  | zero=>simp [extend,Term.subst]
  | succ i=>exact term_subst_of_not_mem _ _ _ (h i (by omega))

theorem translateExtendTruth (p : Fm) (ρ : Nat→Term) (a : Term) :
    Dg.Has (translate (extend a ρ) p) ↔ p.holds (extend (mkNumber Dg a) (fun i=>mkNumber Dg (ρ i))) := by
  have e : (fun i=>mkNumber Dg (extend a ρ i))=extend (mkNumber Dg a) (fun i=>mkNumber Dg (ρ i)) := by
    funext i;cases i <;> rfl
  rw [translateTruth Dg,e]

theorem canonicalFmInduction (p : Fm) (ρ : Nat→Term)
    (base : p.holds (extend Aperture.PRA.Z (fun i=>mkNumber Dg (ρ i))))
    (step : ∀ x : Number Dg,p.holds (extend x (fun i=>mkNumber Dg (ρ i))) →
      p.holds (extend (Aperture.PRA.S x) (fun i=>mkNumber Dg (ρ i))))
    (x : Number Dg) : p.holds (extend x (fun i=>mkNumber Dg (ρ i))) := by
  let z:=freshVar ((List.ofFn (fun i : Fin p.bound=>ρ i.val)).flatMap Term.vars)
  have hz (i : Nat) (hi : i<p.bound) : z∉(ρ i).vars := by
    intro h
    exact freshVar_not_mem _ (List.mem_flatMap.mpr ⟨ρ i,List.mem_ofFn.mpr ⟨⟨i,hi⟩,rfl⟩,h⟩)
  let σ:=extend (.var z) ρ
  let P:=translate σ p
  have sub (a : Term) (safe : SafeSubst0 z a P) :
      Dg.Has (P.subst0 z a) ↔ p.holds (extend (mkNumber Dg a) (fun i=>mkNumber Dg (ρ i))) := by
    rw [translateSubstHas Dg p σ z a safe,translateExtendSubst p ρ z a hz]
    exact translateExtendTruth Dg p ρ a
  have safe0 : SafeSubst0 z .zero P := by
    induction P <;> simp_all [SafeSubst0,Term.vars]
  have safeS : SafeSubst0 z (.succ (.var z)) P := safeSuccVar (safeNumSelf z P)
  have b0 : Dg.Has (P.subst0 z .zero) := (sub _ safe0).mpr (by rw [←ZValue Dg];exact base)
  let Step := L2.Form.imp P (P.subst0 z (.succ (.var z)))
  have allStep : Dg.Has (.all0 z Step) := by
    apply Classical.byContradiction
    intro h
    obtain ⟨y,_,_,hy,bad⟩:=Dg.counter h
    have hyP : y∉boundNums P := by intro h;exact hy (by simp [Step,boundNums,h])
    have sy : SafeSubst0 z (.var y) P := safeVarOfNoBind z y P hyP
    have sys : SafeSubst0 z (.succ (.var y)) P := safeSuccVar sy
    apply bad
    change Dg.Has (.imp (P.subst0 z (.var y)) ((P.subst0 z (.succ (.var z))).subst0 z (.var y)))
    rw [formulaSubstChain]
    apply (Dg.imp).mpr
    intro h
    apply (sub _ sys).mpr
    rw [←succValue Dg (.var y)]
    exact step _ ((sub _ sy).mp h)
  have indAx := Dg.proof (lift (T:=T) (Γ:=[]) (.ax (.ind z P (translateArith p σ) safe0 safeS)))
  have allP : Dg.Has (.all0 z P) := Dg.mp (Dg.mp indAx b0) allStep
  -- Normalize the bound names once for the requested representative,
  -- so the final universal elimination is literally capture-free.
  let a:=representative Dg x
  let A:=translate (fun i=>(σ i).subst z a) p
  let used:=z::(a.vars++P.freeNumVars++boundNums P++A.freeNumVars++boundNums A)
  let N:=freshVar used
  have low (v : Nat) (h : v∈used) : v<N := by unfold N freshVar;have :=le_maxVar h;omega
  have zn : z<N:=low z (by simp [used])
  have an : ∀ v∈a.vars,v<N:=fun v h=>low v (by simp [used,h])
  have hp : NamesBelow P N:=by intro v h;apply low;rcases List.mem_append.mp h with h|h <;> simp [used,h]
  have ha : NamesBelow A N:=by intro v h;apply low;rcases List.mem_append.mp h with h|h <;> simp [used,h]
  let Q:=alphaNormalize P N
  have qAll : Dg.Has (.all0 z Q) := by
    have d : D T [.all0 z P] (.all0 z Q) := by
      obtain ⟨_,pToQ,_⟩:=alphaSpec (T:=T) P N hp
      apply gen0 (x:=z) (mp (weaken pToQ (by simp)) (all0Self (x:=z) (p:=P) (hyp (by simp))))
      intro f hf
      simp at hf
      subst f
      simp [L2.Form.freeNumVars]
    exact Dg.apply d (by intro f hf;simp at hf;subst f;exact allP)
  have hQ : Dg.Has (Q.subst0 z a) :=
    Dg.apply (Γ:=[.all0 z Q]) (all0Elim (hyp (by simp)) a (alphaSafeBelow P N z a an))
      (by intro f hf;simp at hf;subst f;exact qAll)
  have eq : Q.subst0 z a=alphaNormalize A N:=translateSubstNorm p σ z a N zn hp ha
  rw [eq] at hQ
  obtain ⟨_,_,back⟩:=alphaSpec (T:=T) A N ha
  have hA : Dg.Has A := Dg.mp (Dg.proof back) hQ
  rw [show A=translate (extend a ρ) p from translateExtendSubst p ρ z a hz] at hA
  have finish := (translateExtendTruth Dg p ρ a).mp hA
  rw [representativeExact Dg x] at finish
  exact finish

open L2Logic.CodedOmega

def termRoster (n : Nat) : Term :=
  (readTerm (unpair n).1 (unpair n).2).getD .zero

theorem termRosterSurj (a : Term) : ∃ n,termRoster n=a := by
  refine ⟨pair (termHeight a) (termCode a),?_⟩
  simp [termRoster,unpair_pair,readTerm_code]

theorem numberModel : Aperture.PRA.Model (Number Dg) where
  toEquations := numberEquations Dg
  induction p h base step x := by
    let ν := fun n=>mkNumber Dg (termRoster n)
    have surj : ∀ x : Number Dg, ∃ n,ν n=x := by
      intro x
      obtain ⟨n,hn⟩:=termRosterSurj (representative Dg x)
      exact ⟨n,by simp [ν,hn,representativeExact]⟩
    obtain ⟨f,hf⟩:=Aperture.PRA.Object.reifyQF ν surj h
    apply (hf x).mp
    exact canonicalFmInduction Dg f termRoster ((hf _).mpr base)
      (fun y hy=>(hf _).mpr (step y ((hf y).mp hy))) x

#print axioms canonicalFmInduction
#print axioms numberModel
end
end L2Logic.ACA0.ArithmeticHenkin
