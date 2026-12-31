import ParameterFreeReadersCoding.EnvEvalFormula
set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace ParameterFreeReaders.Buchholz.ID.ND
open Aperture.Bridge ParameterFreeReaders.Numeric
open PRSource (graphAtom graphBody graphRename graphAt NTerm.shiftAt)
open Candidates (envConsPR useSequent)
open _root_.ParameterFreeReaders.Buchholz.ID.Candidates.ND (Derives hyp weaken theoremIn andIntro andLeft andRight orLeft orRight orElim)
variable {B : Bank} {truth : Nat→List Nat→Bool}

def lookup (e : NTerm) (σ : Nat→NTerm) (i : Nat) : Formula :=
  graphAtom pathLookupPR [e,.num i] (σ i)

theorem lookupMem (xs : List Nat) (e : NTerm) (σ : Nat→NTerm) (i : Nat) (hi : i∈xs) :
    lookup e σ i∈envRoster xs e σ := List.mem_map.mpr ⟨i,hi,rfl⟩

/-- The finite membership witness is chosen by a structural bounded
search using decidable NNF equality, not Classical.choice. -/
def lookupRosterWitness : (xs : List Nat) → (e : NTerm) → (σ : Nat→NTerm) → (a : Formula) →
    (h : a∈envRoster xs e σ) → {i : Nat // i∈xs ∧ lookup e σ i=a}
  | [],_,_,_,h=>False.elim (List.not_mem_nil h)
  | i::xs,e,σ,a,h=>
    if he : lookup e σ i=a then ⟨i,List.mem_cons_self,he⟩ else
      let hm: a∈lookup e σ i::envRoster xs e σ := h
      let ht := (List.mem_cons.mp hm).resolve_left (Ne.symm he)
      let w:=lookupRosterWitness xs e σ a ht
      ⟨w.val,List.mem_cons_of_mem _ w.property.1,w.property.2⟩

/-- Explicit conclusion transport for finite source proof data. -/
def lookupProofCast {Γ : Sequent} {P Q : Formula} (d : Derives B truth Γ P) (h : P=Q) : Derives B truth Γ Q := h ▸ d

/-- Two literal finite source proofs with only the prescribed finite
lookup hypotheses. The represented formula and its translation are
actual NNF syntax, not semantic truth. -/
structure LookupEquiv (B : Bank) (truth : Nat→List Nat→Bool)
    (xs : List Nat) (e : NTerm) (σ : Nat→NTerm) (P Q : Formula) where
  forward : Derives B truth (P::envRoster xs e σ) Q
  backward : Derives B truth (Q::envRoster xs e σ) P

namespace LookupEquiv
variable {xs ys : List Nat} {e : NTerm} {σ : Nat→NTerm} {P Q R S : Formula}

def refl (xs : List Nat) (e : NTerm) (σ : Nat→NTerm) (P : Formula) : LookupEquiv B truth xs e σ P P :=
  ⟨hyp List.mem_cons_self,hyp List.mem_cons_self⟩

def applyForward (h : LookupEquiv B truth xs e σ P Q) {Γ : Sequent}
    (hp : Derives B truth Γ P) (hr : ∀ i∈xs,Derives B truth Γ (lookup e σ i)) : Derives B truth Γ Q :=
  useSequent (P::envRoster xs e σ) h.forward (fun a ha=>by
    by_cases he : a=P
    · subst a; exact hp
    · have hm: a∈envRoster xs e σ := (List.mem_cons.mp ha).resolve_left he
      let w:=lookupRosterWitness xs e σ a hm
      exact lookupProofCast (hr w.val w.property.1) w.property.2)

def applyBackward (h : LookupEquiv B truth xs e σ P Q) {Γ : Sequent}
    (hp : Derives B truth Γ Q) (hr : ∀ i∈xs,Derives B truth Γ (lookup e σ i)) : Derives B truth Γ P :=
  useSequent (Q::envRoster xs e σ) h.backward (fun a ha=>by
    by_cases he : a=Q
    · subst a; exact hp
    · have hm: a∈envRoster xs e σ := (List.mem_cons.mp ha).resolve_left he
      let w:=lookupRosterWitness xs e σ a hm
      exact lookupProofCast (hr w.val w.property.1) w.property.2)

def neg (h : LookupEquiv B truth xs e σ P Q) : LookupEquiv B truth xs e σ P.neg Q.neg where
  forward:=by
    change StandardProof B truth (Q.neg::P.neg.neg::(envRoster xs e σ).map Formula.neg)
    rw [Formula.neg_neg]
    exact StandardProof.weaken (by simp only [Sequent.Sub,List.map_cons,Formula.neg_neg,List.mem_cons]; grind) h.backward
  backward:=by
    change StandardProof B truth (P.neg::Q.neg.neg::(envRoster xs e σ).map Formula.neg)
    rw [Formula.neg_neg]
    exact StandardProof.weaken (by simp only [Sequent.Sub,List.map_cons,Formula.neg_neg,List.mem_cons]; grind) h.forward

/-- Combining the actual two premise derivations merely joins their
finite lookup rosters. -/
def conj (h : LookupEquiv B truth xs e σ P Q) (g : LookupEquiv B truth ys e σ R S) :
    LookupEquiv B truth (xs++ys) e σ (.conj P R) (.conj Q S) where
  forward:=by
    have hp : Derives B truth ((Formula.conj P R)::envRoster (xs++ys) e σ) (.conj P R):=hyp List.mem_cons_self
    exact andIntro (h.applyForward (andLeft hp) (fun i hi=>hyp (List.mem_cons_of_mem _ (lookupMem _ _ _ _ (List.mem_append.mpr (Or.inl hi))))))
      (g.applyForward (andRight hp) (fun i hi=>hyp (List.mem_cons_of_mem _ (lookupMem _ _ _ _ (List.mem_append.mpr (Or.inr hi))))))
  backward:=by
    have hp : Derives B truth ((Formula.conj Q S)::envRoster (xs++ys) e σ) (.conj Q S):=hyp List.mem_cons_self
    exact andIntro (h.applyBackward (andLeft hp) (fun i hi=>hyp (List.mem_cons_of_mem _ (lookupMem _ _ _ _ (List.mem_append.mpr (Or.inl hi))))))
      (g.applyBackward (andRight hp) (fun i hi=>hyp (List.mem_cons_of_mem _ (lookupMem _ _ _ _ (List.mem_append.mpr (Or.inr hi))))))

def disj (h : LookupEquiv B truth xs e σ P Q) (g : LookupEquiv B truth ys e σ R S) :
    LookupEquiv B truth (xs++ys) e σ (.disj P R) (.disj Q S) := by
  have h' := (h.neg.conj g.neg).neg
  simpa only [Formula.neg,Formula.neg_neg] using h'
end LookupEquiv

/-- Read a fixed term from an actual lookup proof (or no proof for a
numeral). All arithmetic operations are literal graph formulas. -/
def envTermFrom (parity : PRSource.GraphParity truth) (t : NTerm) (e : NTerm) (σ : Nat→NTerm)
    {Γ : Sequent} (hr : ∀ i∈t.free,Derives B truth Γ (lookup e σ i)) :
    Derives B truth Γ (graphAtom (envTermPR t) [e] (t.subst σ)) := by
  cases t with
  | num n=>exact theoremIn (envTermGraphConst parity n e)
  | var i=>
    exact useSequent [lookup e σ i] (envTermGraphVar parity i 0 e (σ i)) (fun a ha=>by
      have he:=List.mem_singleton.mp ha; subst a; exact hr i (by simp [NTerm.free]))
  | shifted i k=>
    exact useSequent [lookup e σ i] (envTermGraphVar parity i (k+1) e (σ i)) (fun a ha=>by
      have he:=List.mem_singleton.mp ha; subst a; exact hr i (by simp [NTerm.free]))

private theorem substArgZero (v : NTerm) : (NTerm.var 0).subst (argSub v)=v := rfl

theorem envBindAt (l : EnvLiteral) (b : Bool) (ts : List NTerm) (e : NTerm) (acc : List NTerm) (v : NTerm) :
    (envBind l b ts (e.rename Nat.succ) (acc.map (NTerm.rename Nat.succ)++[NTerm.var 0])).at v=
      envBind l b ts e (acc++[v]) := by
  rw [Formula.at,envBindSubst,NTerm.shiftAt]
  congr 1
  simp only [List.map_append,List.map_map,List.map_cons,List.map_nil,Function.comp_def,NTerm.shiftAt,substArgZero]
  simp

/-- Equality transport at one actual evaluated argument position,
independently of whether the literal is an arithmetic or row atom. -/
def envLiteralTransport (eq : Nat) (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y) (l : EnvLiteral) (b : Bool)
    (pre post : List NTerm) (v w : NTerm) {Γ : Sequent}
    (d : Derives B truth Γ (l.form b (pre++[v]++post)))
    (deq : Derives B truth Γ (.arith eq [v,w] true)) :
    Derives B truth Γ (l.form b (pre++[w]++post)) := by
  let A:=l.form b (pre.map (NTerm.rename Nat.succ)++[.var 0]++post.map (NTerm.rename Nat.succ))
  have hAt (z : NTerm) : A.at z=l.form b (pre++[z]++post) := by
    unfold A
    rw [Formula.at,l.formSubst]
    congr 1
    simp only [List.map_append,List.map_map,List.map_cons,List.map_nil,Function.comp_def,NTerm.shiftAt,substArgZero]
    simp
  have tr:=StandardProof.equalityTransport (B:=B) eq hEq A v w
  rw [hAt,hAt] at tr
  apply useSequent [l.form b (pre++[v]++post),.arith eq [v,w] true]
  · exact tr.weaken (by simp only [Sequent.Sub,List.map_cons,List.map_nil,Formula.neg,List.mem_cons,List.not_mem_nil,or_false]; grind)
  · intro a ha
    by_cases he : a=l.form b (pre++[v]++post)
    · subst a; exact d
    · have h:= (List.mem_cons.mp ha).resolve_left he
      have h':=List.mem_singleton.mp h
      subst a; exact deq

#print axioms LookupEquiv.neg
#print axioms LookupEquiv.conj
#print axioms envTermFrom
#print axioms envLiteralTransport
end ParameterFreeReaders.Buchholz.ID.ND
