import ParameterFreeReadersCoding.OracleTaskLocal
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.ND
open Aperture.Bridge
open PRSource (graphAtom GraphParity graphRename)
open Candidates (useSequent envConsPR Guard graphGuard)
open Candidates.ND (Derives hyp andIntro andLeft andRight existsElim weaken)
variable {B : Bank} {truth : Nat→List Nat→Bool}

def taskExEnvEq (parity : GraphParity truth) (eq : Nat)
    (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y) (x a b e u v : NTerm) :
    StandardProof B truth [.arith eq [u,v] true,
      .arith eq [x,a.succ] false,.arith eq [x,b.succ] false,
      (graphAtom envConsPR [a,e] u).neg,(graphAtom envConsPR [b,e] v).neg] := by
  apply guardedArithmetic [⟨eq,[x,a.succ],true⟩,⟨eq,[x,b.succ],true⟩,
    graphGuard envConsPR [a,e] u,graphGuard envConsPR [b,e] v] ⟨eq,[u,v],true⟩
  intro env h
  have ha:=(hEq _ _).mp (h ⟨eq,[x,a.succ],true⟩ (by simp))
  have hb:=(hEq _ _).mp (h ⟨eq,[x,b.succ],true⟩ (by simp))
  have hu:=(envConsGuard parity a e u env).mp (h (graphGuard envConsPR [a,e] u) (by simp))
  have hv:=(envConsGuard parity b e v env).mp (h (graphGuard envConsPR [b,e] v) (by simp))
  have hab:a.eval env=b.eval env := by
    simp only [NTerm.succ,NTerm.eval_add] at ha hb
    omega
  apply (hEq _ _).mpr
  change u.eval env=v.eval env
  rw [hu,hv,hab]

def oracleEnvTransport (eq oracle : Nat) (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y)
    (W C : Formula) (u v : NTerm) {Γ : Sequent}
    (d : Derives B truth Γ (envEvalOracle C oracle W u))
    (h : Derives B truth Γ (.arith eq [u,v] true)) :
    Derives B truth Γ (envEvalOracle C oracle W v) := by
  let A:=envEvalOracle C oracle W.shiftParams (.var 0)
  have hAt (z : NTerm) : A.at z=envEvalOracle C oracle W z := by
    unfold A
    rw [Formula.at,envEvalOracleSubst,show W.shiftParams.subst (subLift (argSub z))=W from shiftedAt W z]
    rfl
  have tr:=StandardProof.equalityTransport (B:=B) eq hEq A u v
  rw [hAt,hAt] at tr
  apply useSequent [envEvalOracle C oracle W u,.arith eq [u,v] true]
  · exact tr.weaken (by simp only [Sequent.Sub,List.map_cons,List.map_nil,Formula.neg,List.mem_cons,List.not_mem_nil,or_false]; grind)
  · intro q hq
    by_cases he:q=envEvalOracle C oracle W u
    · subst q; exact d
    · have he':q=.arith eq [u,v] true := by simpa [he] using hq
      subst q; exact h

/-- The existential entry stores exactly one plus its selected number.
Any readback of that number determines the same extended environment. -/
def taskExSelected (parity : GraphParity truth) (eq oracle : Nat) (W C : Formula)
    (x a e e' : NTerm) (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y) :
    Derives B truth [taskActiveSpec eq oracle W (.ex C) e x,.arith eq [x,a.succ] true,
      graphAtom envConsPR [a,e] e'] (envEvalOracle C oracle W e') := by
  let P:=taskActiveSpec eq oracle W (.ex C) e x
  let E:=Formula.arith eq [x,a.succ] true
  let G:=graphAtom envConsPR [a,e] e'
  let Γ:=[P,E,G]
  have hp : Derives B truth Γ P:=hyp List.mem_cons_self
  change Derives B truth Γ _
  unfold P taskActiveSpec at hp
  apply existsElim hp
  let Δ₁:=taskExInner eq oracle W.shiftParams C (e.rename Nat.succ) (x.rename Nat.succ) (.var 0)::Γ.map (Formula.rename Nat.succ)
  have h₁ : Derives B truth Δ₁ (taskExInner eq oracle W.shiftParams C (e.rename Nat.succ) (x.rename Nat.succ) (.var 0)):=hyp List.mem_cons_self
  rw [Formula.rename_as_subst,envEvalOracleSubst]
  have shiftW (V : Formula) : V.subst (subLift (NTerm.var ∘ Nat.succ))=V.shiftParams := by
    rw [Formula.shiftParams,Formula.rename_as_subst]
    congr 1
    funext i; cases i <;> rfl
  have w₁ := shiftW W
  rw [w₁,←NTerm.rename_as_subst]
  change Derives B truth Δ₁ (envEvalOracle C oracle W.shiftParams (e'.rename Nat.succ))
  unfold taskExInner at h₁
  apply existsElim h₁
  rw [Formula.rename_as_subst,envEvalOracleSubst]
  have w₂ := shiftW W.shiftParams
  rw [w₂]
  rw [←NTerm.rename_as_subst]
  let W₂:=W.shiftParams.shiftParams
  let x₂:=shiftT2 x
  let a₂:=shiftT2 a
  let e₂:=shiftT2 e
  let v₂:=shiftT2 e'
  let H:=Formula.conj (.arith eq [x₂,(.var 1 : NTerm).succ] true)
    (.conj (graphAtom envConsPR [.var 1,e₂] (.var 0)) (envEvalOracle C oracle W₂ (.var 0)))
  let Δ:=H::Δ₁.map (Formula.rename Nat.succ)
  change Derives B truth Δ (envEvalOracle C oracle W₂ v₂)
  have hH : Derives B truth Δ H:=hyp List.mem_cons_self
  have hA : Derives B truth Δ (.arith eq [x₂,(.var 1 : NTerm).succ] true):=andLeft hH
  have hB : Derives B truth Δ (.arith eq [x₂,a₂.succ] true):=by
    apply hyp
    apply List.mem_cons_of_mem
    apply List.mem_map.mpr
    refine ⟨E.rename Nat.succ,?_,?_⟩
    · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨E,List.mem_cons_of_mem _ List.mem_cons_self,rfl⟩)
    · cases a <;> rfl
  have hU : Derives B truth Δ (graphAtom envConsPR [.var 1,e₂] (.var 0)):=andLeft (andRight hH)
  have hV : Derives B truth Δ (graphAtom envConsPR [a₂,e₂] v₂):=by
    apply hyp
    apply List.mem_cons_of_mem
    apply List.mem_map.mpr
    refine ⟨G.rename Nat.succ,?_,?_⟩
    · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨G,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),rfl⟩)
    · rw [graphRename,graphRename]
      rfl
  apply oracleEnvTransport eq oracle hEq W₂ C (.var 0) v₂ (andRight (andRight hH))
  apply useSequent [.arith eq [x₂,(.var 1 : NTerm).succ] true,.arith eq [x₂,a₂.succ] true,
    graphAtom envConsPR [.var 1,e₂] (.var 0),graphAtom envConsPR [a₂,e₂] v₂]
    (taskExEnvEq parity eq hEq x₂ (.var 1) a₂ e₂ (.var 0) v₂)
  intro q hq
  by_cases h:q=.arith eq [x₂,(.var 1 : NTerm).succ] true
  · subst q; exact hA
  by_cases h':q=.arith eq [x₂,a₂.succ] true
  · subst q; exact hB
  by_cases h'':q=graphAtom envConsPR [.var 1,e₂] (.var 0)
  · subst q; exact hU
  have he:q=graphAtom envConsPR [a₂,e₂] v₂ := by simpa [h,h',h''] using hq
  subst q; exact hV

#print axioms taskExSelected
end ParameterFreeReaders.Buchholz.ID.ND
