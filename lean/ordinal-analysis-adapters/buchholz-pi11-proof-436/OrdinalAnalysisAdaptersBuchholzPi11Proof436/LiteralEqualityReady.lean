import OrdinalAnalysisAdaptersBuchholzPi11Proof436.LiteralEqualityModel
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open Aperture.Bridge Aperture.PRA
open Aperture.PRA.Object (Tm Fm)

theorem arithInGuards {Δ : Sequent} {A : Formula} (hA : A∈Δ) (ha : A.arithmeticLiteral) :
    A∈atomicGuards Δ :=
  List.mem_append.mpr (Or.inl (List.mem_filter.mpr ⟨hA,by cases A <;> simp_all [Formula.arithmeticLiteral,onlyArith]⟩))

theorem conflictInGuards {Δ : Sequent} {P Q A : Formula} (hp:P∈Δ) (hq:Q∈Δ)
    (he : conflictGuard P Q=some A) : A∈atomicGuards Δ :=
  List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr ⟨P,hp,List.mem_filterMap.mpr ⟨Q,hq,he⟩⟩))

theorem modelArithNeg {M : Type} [Ops M] [Model M] (ν : Nat→M) (history : PR 2) (op : PR 3)
    (A : Formula) (hA : A.arithmeticLiteral) :
    (praLiteral history op A.neg).holds ν ↔ ¬(praLiteral history op A).holds ν := by
  cases A with
  | arith s args b=>cases b <;> simp [Formula.neg,modelLiteralArith]
  | _=>cases hA

theorem atomicTransportClausePRA (history : PR 2) (op : PR 3) (A : Formula) (ha : A.rank=0)
    (Δ : Sequent) (hΔ : ∀ P∈Δ,P.arithmeticLiteral) (f g : Nat→NTerm)
    (law : ModelEqualUnder history op Δ f g) :
    ClauseProof history op ((A.subst f).neg::A.subst g::Δ) := by
  unfold ClauseProof
  apply Aperture.PRA.Object.complete
  intro M _ _ _ ν _
  classical
  apply (praClauseHolds _ _ _ ν).mpr
  let G := (A.subst f).neg::A.subst g::Δ
  by_cases hside : ∃ P∈Δ,(praLiteral history op P).holds ν
  · obtain ⟨P,hP,ht⟩:=hside
    exact ⟨P,arithInGuards (Δ:=G) (by simp [G,hP]) (hΔ P hP),ht⟩
  · have hs : ∀ P∈Δ,¬(praLiteral history op P).holds ν :=
      fun P hp h=>hside ⟨P,hp,h⟩
    have he := law M ν hs
    have heq : (fun i=>(praNTerm (f i)).val ν)=(fun i=>(praNTerm (g i)).val ν) := funext he
    cases A with
    | arith s args b=>
      have hF : ((Formula.arith s args b).subst f).arithmeticLiteral:=by trivial
      have hG : ((Formula.arith s args b).subst g).arithmeticLiteral:=by trivial
      have eq :
          (praLiteral history op ((Formula.arith s args b).subst f)).holds ν ↔
          (praLiteral history op ((Formula.arith s args b).subst g)).holds ν := by
        rw [modelArithSubst,modelArithSubst,heq]
      by_cases hh:(praLiteral history op ((Formula.arith s args b).subst g)).holds ν
      · exact ⟨_,arithInGuards (Δ:=G) (by simp [G]) hG,hh⟩
      · exact ⟨_,arithInGuards (Δ:=G) (by simp [G]) (by cases b <;> trivial),
          (modelArithNeg ν history op _ hF).mpr (fun h=>hh (eq.mp h))⟩
    | row i v b=>
      have eq : (praNTerm (v.subst f)).val ν=(praNTerm (v.subst g)).val ν := by
        rw [modelNTermSubst,modelNTermSubst,heq]
      cases b
      · exact ⟨.arith eqSymbol [v.subst f,v.subst g] true,
          conflictInGuards (Δ:=G) (P:=.row i (v.subst f) true) (Q:=.row i (v.subst g) false)
            (by simp [G,Formula.subst,Formula.neg]) (by simp [G,Formula.subst]) (by simp [conflictGuard]),
          (eqAtomModel history op _ _ ν).mpr eq⟩
      · exact ⟨.arith eqSymbol [v.subst g,v.subst f] true,
          conflictInGuards (Δ:=G) (P:=.row i (v.subst g) true) (Q:=.row i (v.subst f) false)
            (by simp [G,Formula.subst]) (by simp [G,Formula.subst,Formula.neg]) (by simp [conflictGuard]),
          (eqAtomModel history op _ _ ν).mpr eq.symm⟩
    | _=>simp [Formula.rank] at ha

namespace PRAReady
variable {history : PR 2} {op : PR 3} {B : Bank} {truth : Nat→List Nat→Bool}

theorem atomicTransport (A : Formula) (ha : A.rank=0) (Δ : Sequent) (hΔ : ∀ P∈Δ,P.arithmeticLiteral)
    (f g : Nat→NTerm) (he : EqualUnder truth Δ f g) (law : ModelEqualUnder history op Δ f g) :
    PRAReady history op (StandardProof.atomicTransport (B:=B) A ha Δ hΔ f g he) := by
  intro C hC
  have e:C=(A.subst f).neg::A.subst g::Δ:=by simpa [StandardProof.atomicTransport,StandardProof.atomicRoster] using hC
  rw [e]
  exact atomicTransportClausePRA history op A ha Δ hΔ f g law

theorem conj (Δ : Sequent) (A D : Formula) (d : StandardProof B truth (A::Δ))
    (e : StandardProof B truth (D::Δ)) (hd : PRAReady history op d) (he : PRAReady history op e) :
    PRAReady history op (.conj Δ A D d e) := fun a ha=>(List.mem_append.mp ha).elim (hd a) (he a)

theorem disj (Δ : Sequent) (A D : Formula) (r : Bool)
    (d : StandardProof B truth ((if r then D else A)::Δ)) (hd : PRAReady history op d) :
    PRAReady history op (.disj Δ A D r d) := hd

theorem transport (A : Formula) (Δ : Sequent) (hΔ : ∀ P∈Δ,P.arithmeticLiteral)
    (f g : Nat→NTerm) (he : EqualUnder truth Δ f g) (law : ModelEqualUnder history op Δ f g) :
    PRAReady history op (StandardProof.transport (B:=B) A Δ hΔ f g he) := by
  induction A generalizing Δ f g with
  | arith s args b=>exact atomicTransport _ rfl _ _ _ _ _ law
  | row i v b=>exact atomicTransport _ rfl _ _ _ _ _ law
  | conj A D ih jh=>
    unfold StandardProof.transport
    apply weaken
    apply conj
    · apply weaken
      apply disj
      exact ih _ _ _ _ _ law
    · apply weaken
      apply disj
      exact jh _ _ _ _ _ law
  | disj A D ih jh=>
    unfold StandardProof.transport
    apply conj
    · apply weaken
      apply disj
      apply weaken
      exact ih _ _ _ _ _ law
    · apply weaken
      apply disj
      apply weaken
      exact jh _ _ _ _ _ law
  | all A ih=>
    unfold StandardProof.transport
    apply weaken
    apply all
    apply weaken
    apply ex
    apply castType (e:=by rw [Formula.shiftParams_at_var])
    exact ih _ _ _ _ _ (law.lift hΔ)
  | ex A ih=>
    unfold StandardProof.transport
    apply all
    apply weaken
    apply ex
    apply castType (e:=by rw [Formula.shiftParams_at_var])
    apply weaken
    exact ih _ _ _ _ _ (law.lift hΔ)

theorem equalityTransport (hEq : ∀ x y,truth eqSymbol [x,y]=true ↔ x=y)
    (A : Formula) (t u : NTerm) :
    PRAReady history op (StandardProof.equalityTransport (B:=B) eqSymbol hEq A t u) := by
  unfold StandardProof.equalityTransport
  apply transport
  intro M _ _ ν h i
  have ht : (praLiteral history op (.arith eqSymbol [t,u] true)).holds ν := by
    classical
    apply Classical.byContradiction
    intro ht
    exact h (.arith eqSymbol [t,u] false) (by simp)
      ((modelLiteralArith ν history op eqSymbol [t,u] false).mpr
        (fun h=>ht ((modelLiteralArith ν history op eqSymbol [t,u] true).mpr h)))
  cases i with
  | zero=>exact (eqAtomModel _ _ _ _ _).mp ht
  | succ i=>rfl

#print axioms equalityTransport
end PRAReady
end ParameterFreeReaders.Buchholz.ID.Candidates
