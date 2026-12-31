import PRAL2BridgeMathlib436.ComputedAtomicTruth

/-! Literal truth of arbitrary quantifier-free arithmetic formula-code
templates from an arbitrary-PRA-model proof of their numerical meaning.
This is a reusable arithmetic-schema interpretation, not a theorem-list
oracle or a standard-natural-number validity shortcut. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.CodedOmega.Literal.L2Transfer
open L2Logic.L2 L2Logic.ACA0.Context L2Logic.Arithmetized PALogic.Spec.PA PALogic.PRRepresentation Aperture.Bridge Aperture.Code
open Aperture.PRA Aperture.PRA.Packed
open Aperture.PRA.Object (Fm Tm)
open scoped Aperture.PRA.Packed
open LogicCommon.Hilbert ModelArithmetic
attribute [local instance] Classical.propDecidable
variable {T : L2.Form→Prop} {Γ : List L2.Form}

inductive QFCode (m : Nat) where
  | eq (p q : PR m)
  | lt (p q : PR m)
  | imp (p q : QFCode m)
  | neg (p : QFCode m)

namespace QFCode
variable {m : Nat}

def code : QFCode m→PR m
  | .eq p q=>code2 0 p q
  | .lt p q=>code2 1 p q
  | .imp p q=>code2 3 p.code q.code
  | .neg p=>code1 4 p.code

def or (p q : QFCode m) := imp (neg p) q
def iffCode (p q : QFCode m) := neg (imp (imp p q) (neg (imp q p)))

def terms : QFCode m→List (PR m)
  | .eq p q | .lt p q=>[p,q]
  | .imp p q=>p.terms++q.terms
  | .neg p=>p.terms

def source (a : PR m) : QFCode m→Fm
  | .eq p q=>predicateFormula (atomTest 0 a p q)
  | .lt p q=>predicateFormula (atomTest 1 a p q)
  | .imp p q=>.imp (p.source a) (q.source a)
  | .neg p=>(p.source a).neg

def meaning {M : Type} [Ops M] [Model M] (a : PR m) (xs : Fin m→M) : QFCode m→Prop
  | .eq p q=>termEvalM (eval a xs) (eval p xs)=termEvalM (eval a xs) (eval q xs)
  | .lt p q=>termEvalM (eval a xs) (eval p xs)<ₚtermEvalM (eval a xs) (eval q xs)
  | .imp p q=>p.meaning a xs→q.meaning a xs
  | .neg p=>¬p.meaning a xs

theorem sourceMeaning {M : Type} [Ops M] [Model M] (c : QFCode m) (a : PR m) (ν : Nat→M) :
    (c.source a).holds ν ↔ c.meaning a (fun i=>ν i.val) := by
  induction c with
  | eq p q =>
    simp only [source,predicateFormula,Fm.holds,programTm,Tm.val,Tm.valSucc,Tm.valZero]
    change eval (atomTest 0 a p q) (fun i=>ν i.val)=O ↔ _
    rw [atomTestM]
    simp only [ite_true]
    by_cases h:termEvalM (eval a (fun i=>ν i.val)) (eval p (fun i=>ν i.val))=
      termEvalM (eval a (fun i=>ν i.val)) (eval q (fun i=>ν i.val))
    · simp [h,meaning]
    · have nz : (Z:M)≠O:=fun e=>Equations.nz _ e.symm
      simp [h,meaning,nz]
  | lt p q =>
    simp only [source,predicateFormula,Fm.holds,programTm,Tm.val,Tm.valSucc,Tm.valZero]
    change eval (atomTest 1 a p q) (fun i=>ν i.val)=O ↔ _
    rw [atomTestM]
    by_cases h:termEvalM (eval a (fun i=>ν i.val)) (eval p (fun i=>ν i.val))<ₚ
      termEvalM (eval a (fun i=>ν i.val)) (eval q (fun i=>ν i.val))
    · simp [h,meaning]
    · have nz : (Z:M)≠O:=fun e=>Equations.nz _ e.symm
      simp [h,meaning,nz]
  | imp p q ih jh=>simp only [source,Fm.holds,meaning,ih,jh]
  | neg p ih=>simp only [source,Fm.neg,Fm.holds,meaning,ih]

theorem validCode (c : QFCode m) (ts : Fin m→Term)
    (v : ∀ p∈c.terms,D T Γ ((termValid p).compile ts)) :
    D T Γ ((formValid c.code).compile ts) := by
  induction c with
  | eq p q => exact modelFormAtomicValid 0 (Or.inl rfl) p q ts (v _ (by simp [terms])) (v _ (by simp [terms]))
  | lt p q => exact modelFormAtomicValid 1 (Or.inr rfl) p q ts (v _ (by simp [terms])) (v _ (by simp [terms]))
  | imp p q ih jh=>
    exact modelFormImpValid p.code q.code ts (ih (fun i hi=>v _ (List.mem_append_left _ hi)))
      (jh (fun i hi=>v _ (List.mem_append_right _ hi)))
  | neg p ih=>exact modelFormNegValid p.code ts (ih v)

theorem truthEquiv {R S : Nat} (c : QFCode m) (a b : PR m) (ts : Fin m→Term) (h : InstanceRules T Γ R S)
    (v : ∀ p∈c.terms,D T Γ ((termValid p).compile ts)) :
    D T Γ (translate (envTerms ts) (c.source a)) ↔ D T Γ ((satCode S c.code a b).compile ts) := by
  induction c generalizing Γ with
  | eq p q =>
    exact (predicateRead (atomTest 0 a p q) ts).trans
      (computedAtomTruth h 0 (Or.inl rfl) a b p q ts (v _ (by simp [terms])) (v _ (by simp [terms]))).symm
  | lt p q =>
    exact (predicateRead (atomTest 1 a p q) ts).trans
      (computedAtomTruth h 1 (Or.inr rfl) a b p q ts (v _ (by simp [terms])) (v _ (by simp [terms]))).symm
  | imp p q ih jh =>
    have vp : ∀ i∈p.terms,D T Γ ((termValid i).compile ts):=fun i hi=>v _ (List.mem_append_left _ hi)
    have vq : ∀ i∈q.terms,D T Γ ((termValid i).compile ts):=fun i hi=>v _ (List.mem_append_right _ hi)
    have P:=validCode p ts vp
    have Q:=validCode q ts vq
    constructor
    · intro d
      apply computedImpIntro h p.code q.code a b ts P Q
      apply introImp
      let Δ:=Γ++[(satCode S p.code a b).compile ts]
      have ext : ∀ f∈Γ,f∈Δ:=fun f hf=>List.mem_append_left _ hf
      have hp:= (ih (h.weaken ext) (fun i hi=>weaken (vp i hi) ext)).mpr (hyp (by simp [Δ]))
      exact (jh (h.weaken ext) (fun i hi=>weaken (vq i hi) ext)).mp (mp (weaken d ext) hp)
    · intro d
      apply introImp
      let Δ:=Γ++[translate (envTerms ts) (p.source a)]
      have ext : ∀ f∈Γ,f∈Δ:=fun f hf=>List.mem_append_left _ hf
      have hp:=(ih (h.weaken ext) (fun i hi=>weaken (vp i hi) ext)).mp (hyp (by simp [Δ]))
      have q:= computedMP (h.weaken ext) p.code q.code a b ts (weaken P ext) (weaken Q ext) (weaken d ext) hp
      exact (jh (h.weaken ext) (fun i hi=>weaken (vq i hi) ext)).mpr q
  | neg p ih =>
    have vp : ∀ i∈p.terms,D T Γ ((termValid i).compile ts):=v
    have P:=validCode p ts vp
    constructor
    · intro d
      apply (computedNeg h p.code a b ts P).mpr
      let C:=(satCode S p.code a b).compile ts
      have bot : D T Γ (.imp C .bot) := by
        apply introImp
        let Δ:=Γ++[C]
        have ext : ∀ f∈Γ,f∈Δ:=fun f hf=>List.mem_append_left _ hf
        exact mp (weaken d ext) ((ih (h.weaken ext) (fun i hi=>weaken (vp i hi) ext)).mpr (hyp (by simp [Δ,C])))
      let H:=under T Γ
      have nb : D T Γ (.neg .bot):=H.mp (H.dni _) (eqRefl _)
      exact H.mp (H.contrapos bot) nb
    · intro d
      apply introImp
      let Δ:=Γ++[translate (envTerms ts) (p.source a)]
      have ext : ∀ f∈Γ,f∈Δ:=fun f hf=>List.mem_append_left _ hf
      have hp:=(ih (h.weaken ext) (fun i hi=>weaken (vp i hi) ext)).mp (hyp (by simp [Δ]))
      have neg:=(computedNeg (h.weaken ext) p.code a b ts (weaken P ext)).mp (weaken d ext)
      let H:=under T Δ
      exact H.mp (H.mp (H.ex_falso _ _) neg) hp

theorem truthFromModels {R S : Nat} (c : QFCode m) (a b : PR m) (ts : Fin m→Term) (h : InstanceRules T Γ R S)
    (v : ∀ p∈c.terms,D T Γ ((termValid p).compile ts))
    (law : ∀ (M : Type) [Ops M] [Model M],∀ xs : Fin m→M,c.meaning a xs) :
    D T Γ ((satCode S c.code a b).compile ts) := by
  have src : Aperture.PRA.Object.Derives Aperture.PRA.Object.plain [] (c.source a) := by
    apply Aperture.PRA.Object.complete
    intro M _ _ _ ν _
    exact (sourceMeaning c a ν).mpr (law M _)
  have d : D T [] (translate (envTerms ts) (c.source a)) := praLiteralTransfer (T:=T) src (envTerms ts)
  exact (truthEquiv c a b ts h v).mp (weaken d (by simp))

#print axioms truthFromModels
end QFCode
end L2Logic.CodedOmega.Literal.L2Transfer
