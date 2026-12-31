import ParameterFreeReadersCoding.TaggedEdgeLogic
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open _root_.ParameterFreeReaders.Buchholz.ID.Candidates.ND
  (Derives hyp existsElim andLeft andRight weaken orElim orLeft orRight theoremIn contradiction)
variable {B : Bank} {truth : Nat→List Nat→Bool}

def tagEdgeElim {Γ : Sequent} {q : Formula} (i : Nat) (R : Formula) (a b : NTerm)
    (d : Derives B truth Γ (tagEdge i R a b))
    (body : Derives B truth
      (tagGraph i (.var 0) (a.rename (fun k=>k+2)) ::
       tagGraph i (.var 1) (b.rename (fun k=>k+2)) :: R ::
       (Γ.map (Formula.rename Nat.succ)).map (Formula.rename Nat.succ))
      ((q.rename Nat.succ).rename Nat.succ)) : Derives B truth Γ q := by
  let G1:=tagGraph i (.var 0) (a.rename (fun k=>k+2))
  let G2:=tagGraph i (.var 1) (b.rename (fun k=>k+2))
  let A:=Formula.conj G1 (.conj G2 R)
  let P:=Formula.ex A
  let Δ:=A::P.rename Nat.succ::(Γ.map (Formula.rename Nat.succ)).map (Formula.rename Nat.succ)
  apply existsElim d
  have hp : Derives B truth (P::Γ.map (Formula.rename Nat.succ)) P:=hyp List.mem_cons_self
  apply existsElim hp
  change Derives B truth Δ ((q.rename Nat.succ).rename Nat.succ)
  have hp : Derives B truth Δ A:=hyp List.mem_cons_self
  apply discharge [G1,G2,R] (weaken (by simp [Sequent.Sub,Δ] <;> grind) body)
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  by_cases h:f=G1
  · subst f; exact andLeft hp
  · have he:=hf.resolve_left h
    by_cases h':f=G2
    · subst f; exact andLeft (andRight hp)
    · have e:=he.resolve_left h'
      subst f; exact andRight (andRight hp)

noncomputable def finiteDisjIntro {Γ : Sequent} (eq : Nat) (Fs : List Formula) (F : Formula)
    (h : F∈Fs) (d : Derives B truth Γ F) : Derives B truth Γ (finiteDisj eq Fs) :=
  match Fs with
  | []=>False.elim (List.not_mem_nil h)
  | G::Gs=>by
    by_cases he:F=G
    · subst F; exact orLeft d
    · exact orRight (finiteDisjIntro eq Gs F ((List.mem_cons.mp h).resolve_left he) d)

noncomputable def finiteDisjElim {Γ : Sequent} {q : Formula} (eq : Nat)
    (hEq : ∀ a b,truth eq [a,b]=true ↔ a=b) (Fs : List Formula)
    (d : Derives B truth Γ (finiteDisj eq Fs))
    (h : ∀ F∈Fs,Derives B truth (F::Γ) q) : Derives B truth Γ q := by
  induction Fs generalizing Γ with
  | nil=>
    exact contradiction (theoremIn (.arithmetic eq [.num 0,.num 0] true
      (fun _=>(hEq _ _).mpr rfl))) d
  | cons F Fs ih=>
    apply orElim d (h F List.mem_cons_self)
    apply ih (hyp List.mem_cons_self)
    intro G hg
    exact weaken (by simp [Sequent.Sub] <;> grind) (h G (List.mem_cons_of_mem _ hg))

#print axioms tagEdgeElim
#print axioms finiteDisjElim
end ParameterFreeReaders.Buchholz.ID.Candidates
