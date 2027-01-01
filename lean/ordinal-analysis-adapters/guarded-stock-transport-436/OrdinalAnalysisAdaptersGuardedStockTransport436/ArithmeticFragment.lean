import GuardedSequentEditor.Source.Input

/-! Closed numerical-equation fragment of literal Stock, with guarded
normal certificates. The source conclusion is the original arithmetic
equation, not a guarded assertion or a controller state. -/
set_option autoImplicit false
namespace OrdinalAnalysisAdapters.GuardedStockTransport
open Z3Source RichGentzen RichGentzen.Signed
open StockSponsor.Live.Gentzen (Input)

/-- The exact right-singleton, empty-antecedent numerical equation
inferred by the original Stock inference procedure. -/
abbrev Equation := NumTm × NumTm

def Equation.sequent (j : Equation) : Seq := ⟨[],[Fm.eqN j.1 j.2]⟩

def equationOf : Seq → Option Equation
  | ⟨[],[.eq .nat (.num a) (.num b)]⟩ => some (a,b)
  | _ => none

theorem equationOfExact (q : Seq) (j : Equation) :
    equationOf q = some j ↔ q=j.sequent := by
  constructor
  · intro h
    unfold equationOf at h
    split at h
    · cases h
      rfl
    · contradiction
  · rintro rfl
    rfl

def atomInfer (k : Nat) (p : Pf) : Option Equation :=
  (infer (Ctx.empty k) p).bind equationOf

theorem atomInferExact (k : Nat) (p : Pf) (j : Equation) :
    atomInfer k p = some j ↔ infer (Ctx.empty k) p = some j.sequent := by
  unfold atomInfer
  rw [Option.bind_eq_some_iff]
  constructor
  · rintro ⟨q,e,h⟩
    rw [(equationOfExact q j).mp h] at e
    exact e
  · intro h
    exact ⟨j.sequent,h,(equationOfExact _ _).mpr rfl⟩

/-- The guarded normal syntax keeps the original source proof root as
provenance; its validity is an independent finite cut-free audit,
not a second invocation of the controller. -/
inductive Proof where
  | original (p : Pf)
  | certified (origin : Pf) (certificate : Tree)
  deriving Repr

def translated (j : Equation) : Br :=
  [neg (E.equality .nat (num names j.1) (num names j.2))]

theorem numInjective : ∀ a b : NumTm, num names a = num names b → a=b := by
  intro a
  induction a with
  | var i =>
    intro b h
    cases b <;> simp [num,names,SortTy.level] at h ⊢
    simpa using h
  | zero =>
    intro b h
    cases b <;> simp [num,names] at h ⊢
  | succ a ih =>
    intro b h
    cases b <;> simp [num,names] at h ⊢
    exact ih _ h
  | add a b ih jh =>
    intro c h
    cases c <;> simp [num,names] at h ⊢
    exact ⟨ih _ h.1,jh _ h.2⟩
  | mul a b ih jh =>
    intro c h
    cases c <;> simp [num,names] at h ⊢
    exact ⟨ih _ h.1,jh _ h.2⟩

theorem translatedInjective (a b : Equation) (h : translated a=translated b) : a=b := by
  rcases a with ⟨a₁,a₂⟩
  rcases b with ⟨b₁,b₂⟩
  simp [translated,E.equality] at h
  exact Prod.ext (numInjective _ _ h.2.2.1) (numInjective _ _ h.2.2.2)

/-- Actual canonical checked Stock input, rejecting non-fragment
conclusions or failed source inference. -/
def input {k : Nat} (h : 1<k) (p : Pf) : Option (Input k) :=
  match e : atomInfer k p with
  | none => none
  | some j => some (Input.closedInput h (Fm.eqN j.1 j.2) p ((atomInferExact _ _ _).mp e))

theorem inputSome {k : Nat} (h : 1<k) {p : Pf} {j : Equation}
    (e : atomInfer k p = some j) :
    input h p = some (Input.closedInput h (Fm.eqN j.1 j.2) p ((atomInferExact _ _ _).mp e)) := by
  unfold input
  split
  · rename_i he
    rw [e] at he
    contradiction
  · rename_i j' he
    have eq := Option.some.inj (he.symm.trans e)
    subst j'
    rfl

theorem inputGoal {k : Nat} (h : 1<k) {p : Pf} {j : Equation} {i : Input k}
    (e : atomInfer k p=some j) (hi : input h p=some i) : i.goal=translated j := by
  have x := Option.some.inj (hi.symm.trans (inputSome h e))
  subst i
  exact (Input.closed_goal h (Fm.eqN j.1 j.2) p (by exact (atomInferExact _ _ _).mp e)).trans rfl

def admitted (k : Nat) : Proof → Prop
  | .original p => (atomInfer k p).isSome = true
  | .certified .. => False

def sourceInfer (k : Nat) : Proof → Option Equation
  | .original p => atomInfer k p
  | .certified p t => (atomInfer k p).bind (fun j => if t.audit k (translated j)
      then some j else none)

/-- A normal derivation proves exactly the same ORIGINAL numerical
equation by the independently checked guarded cut-free proof grammar. -/
def sourceNormal (k : Nat) : Proof → Proof → Prop
  | .original p, .certified q t =>
      ∃ j, atomInfer k p=some j ∧ atomInfer k q=some j ∧ t.audit k (translated j)=true
  | _, _ => False

def reflexiveProof : Pf := .eqRefl .nat (.num .zero)
theorem reflexiveAccepted {k : Nat} (h : 1<k) :
    atomInfer k reflexiveProof=some (NumTm.zero,NumTm.zero) := by
  apply (atomInferExact _ _ _).mpr
  have pos : 0<k := by omega
  simp [reflexiveProof,infer,Tm.has,Tm.wf,Tm.ty,NumTm.wf,Ctx.allows,Ctx.empty,SortTy.level,Equation.sequent,Fm.eqN,pos]

#print axioms atomInferExact
#print axioms translatedInjective
#print axioms inputGoal
end OrdinalAnalysisAdapters.GuardedStockTransport
