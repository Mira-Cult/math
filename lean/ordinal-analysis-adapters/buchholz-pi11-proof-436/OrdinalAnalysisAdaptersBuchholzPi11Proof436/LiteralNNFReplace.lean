import OrdinalAnalysisAdaptersBuchholzPi11Proof436.LiteralNNFProof
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open Aperture.Bridge
open L2Logic.Arithmetized L2Logic.L2 L2Logic.ACA0.Context LogicCommon.Hilbert

structure CtxEquiv (T : L2Form→Prop) (Γ : List L2Form) (P Q : L2Form) : Prop where
  forward : Deriv T Γ (.imp P Q)
  backward : Deriv T Γ (.imp Q P)

namespace CtxEquiv
variable {T : L2Form→Prop} {Γ : List L2Form}
theorem ofForm {P Q : L2Form} (h : FormEquiv T P Q) : CtxEquiv T Γ P Q :=
  ⟨weaken h.forward (by simp),weaken h.backward (by simp)⟩
theorem refl (P : L2Form) : CtxEquiv T Γ P P := ofForm (FormEquiv.refl _)
theorem mp {P Q : L2Form} (h : CtxEquiv T Γ P Q) (d : Deriv T Γ P) : Deriv T Γ Q :=
  L2Logic.ACA0.Context.mp h.forward d
theorem mpr {P Q : L2Form} (h : CtxEquiv T Γ P Q) (d : Deriv T Γ Q) : Deriv T Γ P :=
  L2Logic.ACA0.Context.mp h.backward d
theorem symm {P Q : L2Form} (h : CtxEquiv T Γ P Q) : CtxEquiv T Γ Q P := ⟨h.backward,h.forward⟩
theorem weakenTo {Δ : List L2Form} {P Q : L2Form} (h : CtxEquiv T Γ P Q)
    (ext : ∀ f∈Γ,f∈Δ) : CtxEquiv T Δ P Q :=
  ⟨weaken h.forward ext,weaken h.backward ext⟩
theorem trans {P Q R : L2Form} (h : CtxEquiv T Γ P Q) (g : CtxEquiv T Γ Q R) : CtxEquiv T Γ P R := by
  constructor
  · apply introImp
    let ext : ∀ f∈Γ,f∈Γ++[P]:=fun _ hf=>List.mem_append_left _ hf
    exact (g.weakenTo ext).mp ((h.weakenTo ext).mp (hyp (by simp)))
  · apply introImp
    let ext : ∀ f∈Γ,f∈Γ++[R]:=fun _ hf=>List.mem_append_left _ hf
    exact (h.weakenTo ext).mpr ((g.weakenTo ext).mpr (hyp (by simp)))
theorem neg {P Q : L2Form} (h : CtxEquiv T Γ P Q) : CtxEquiv T Γ (.neg P) (.neg Q) :=
  ⟨(under T Γ).contrapos h.backward,(under T Γ).contrapos h.forward⟩
theorem imp {P Q R S : L2Form} (h : CtxEquiv T Γ P Q) (g : CtxEquiv T Γ R S) :
    CtxEquiv T Γ (.imp P R) (.imp Q S) := by
  constructor
  · apply introImp
    apply introImp
    let ext : ∀ f∈Γ,f∈Γ++[.imp P R,Q]:=fun _ hf=>List.mem_append_left _ hf
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using (g.weakenTo ext).mp (L2Logic.ACA0.Context.mp (hyp (by simp)) ((h.weakenTo ext).mpr (hyp (by simp))))
  · apply introImp
    apply introImp
    let ext : ∀ f∈Γ,f∈Γ++[.imp Q S,P]:=fun _ hf=>List.mem_append_left _ hf
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using (g.weakenTo ext).mpr (L2Logic.ACA0.Context.mp (hyp (by simp)) ((h.weakenTo ext).mp (hyp (by simp))))
theorem and {P Q R S : L2Form} (h : CtxEquiv T Γ P Q) (g : CtxEquiv T Γ R S) :
    CtxEquiv T Γ (.and P R) (.and Q S) := (h.imp g.neg).neg

theorem allRel {m n : Nat} (R : Relation (m+1)) (S : Relation (n+1))
    (ts : Fin m→PATerm) (us : Fin n→PATerm)
    (h : ∀ t : PATerm,CtxEquiv T Γ (R.compile (Fin.cases t ts)) (S.compile (Fin.cases t us))) :
    CtxEquiv T Γ ((Relation.all R).compile ts) ((Relation.all S).compile us) := by
  constructor
  · apply introImp
    apply Relation.allCompileIntroFresh S us []
    intro y _ _ _
    have he:∀ f∈Γ,f∈Γ++[(Relation.all R).compile ts]:=fun _ hf=>List.mem_append_left _ hf
    exact ((h (.var y)).weakenTo he).mp (Relation.allCompileElim R ts _ (hyp (by simp)))
  · apply introImp
    apply Relation.allCompileIntroFresh R ts []
    intro y _ _ _
    have he:∀ f∈Γ,f∈Γ++[(Relation.all S).compile us]:=fun _ hf=>List.mem_append_left _ hf
    exact ((h (.var y)).weakenTo he).mpr (Relation.allCompileElim S us _ (hyp (by simp)))

theorem exRel {m n : Nat} (R : Relation (m+1)) (S : Relation (n+1))
    (ts : Fin m→PATerm) (us : Fin n→PATerm)
    (h : ∀ t : PATerm,CtxEquiv T Γ (R.compile (Fin.cases t ts)) (S.compile (Fin.cases t us))) :
    CtxEquiv T Γ ((Relation.ex R).compile ts) ((Relation.ex S).compile us) :=
  (allRel (.neg R) (.neg S) ts us (fun t=>(h t).neg)).neg
end CtxEquiv

def rowRef (j : Nat) : Formula := .row j (.var 0) true

theorem rowRefShift (j : Nat) : (rowRef j).shiftParams=rowRef j := rfl

theorem rowReadbackEquiv {T : L2Form→Prop} (p : PR 2) (op : PR 3) {n : Nat}
    (ts : Fin n→PATerm) (j : Nat) (v : NTerm) :
    FormEquiv T (litFormula p op ts (.row j v true)) (.mem (ntermAt ts v) j) :=
  FormEquiv.ofDerives (fun _=>rowAtomReadback ts j v)

/-- Capture-safe replacement for a selected row is literal substitution
of a comprehended predicate extension. The inserted formula may mention
later rows and arbitrary numerical parameters. -/
theorem nnfReplaceMem {T : L2Form→Prop} {Γ : List L2Form}
    (p : PR 2) (op : PR 3) (A : Formula) (i j : Nat) :
    ∀ (F : Formula) {n : Nat} (ts : Fin n→PATerm),
    (∀ v : PATerm,CtxEquiv T Γ (.mem v j) (litFormula p op (Fin.cases v ts) F)) →
    CtxEquiv T Γ (litFormula p op ts (A.replace i (rowRef j)))
      (litFormula p op ts (A.replace i F)) := by
  induction A with
  | arith s args b=>intro F n ts h; exact CtxEquiv.refl _
  | row k v b=>
    intro F n ts h
    by_cases eq:k=i
    · subst k
      have e : CtxEquiv T Γ (litFormula p op ts (.row j v true)) (litFormula p op ts (F.at v)) :=
        (CtxEquiv.ofForm (rowReadbackEquiv p op ts j v)).trans ((h (ntermAt ts v)).trans
          (CtxEquiv.ofForm (nnfAt (T:=T) p op F ts v)))
      cases b
      · simp only [Formula.replace,ite_true,Bool.false_eq_true,ite_false]
        exact (CtxEquiv.ofForm (nnfNeg p op (rowRef j |>.at v) n ts)).trans
          (e.neg.trans (CtxEquiv.ofForm (nnfNeg p op (F.at v) n ts).symm))
      · simpa only [Formula.replace,ite_true,rowRef,Formula.at,Formula.subst,NTerm.subst,argSub] using e
    · simp [Formula.replace,eq]
      exact CtxEquiv.refl _
  | conj A B ih jh=>
    intro F n ts h
    exact (ih F ts h).and (jh F ts h)
  | disj A B ih jh=>
    intro F n ts h
    exact (ih F ts h).neg.imp (jh F ts h)
  | all A ih=>
    intro F n ts h
    apply CtxEquiv.allRel _ _ ts ts
    intro v
    have h' (w : PATerm) : CtxEquiv T Γ (.mem w j) (litFormula p op (Fin.cases w (Fin.cases v ts)) F.shiftParams) :=
      (h w).trans (CtxEquiv.ofForm (nnfRename p op F (Fin.cases w ts)
        (Fin.cases w (Fin.cases v ts)) (renLift Nat.succ) (by
          intro k
          cases k with
          | zero=>rfl
          | succ k=>simp [renLift,termAtConsSucc])))
    exact ih F.shiftParams _ h'
  | ex A ih=>
    intro F n ts h
    apply CtxEquiv.exRel _ _ ts ts
    intro v
    have h' (w : PATerm) : CtxEquiv T Γ (.mem w j) (litFormula p op (Fin.cases w (Fin.cases v ts)) F.shiftParams) :=
      (h w).trans (CtxEquiv.ofForm (nnfRename p op F (Fin.cases w ts)
        (Fin.cases w (Fin.cases v ts)) (renLift Nat.succ) (by
          intro k
          cases k with
          | zero=>rfl
          | succ k=>simp [renLift,termAtConsSucc])))
    exact ih F.shiftParams _ h'

#print axioms nnfReplaceMem
end ParameterFreeReaders.Buchholz.ID.Candidates
