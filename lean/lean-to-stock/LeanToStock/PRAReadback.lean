import PRAL2Bridge.PRALiteralTransfer
import L2Logic.PAEmbedding
import PRALogic.Semantics
set_option autoImplicit false
namespace LeanToStock
open Aperture.PRA Aperture.PRA.Object Aperture.Bridge
open PALogic.Spec.PA PALogic.PAControls PALogic.PRRepresentation
open L2Logic.L2 L2Logic.ACA0.Context L2Logic.Pi11Controls

/-- Evaluation of the actual compiled term program agrees with the original
PRA term, including arbitrary finite argument arities. -/
theorem termProgramEval (t : Tm) (k : Nat) (hk : t.bound≤k) (ν : Nat→Nat) :
    (termProgram k t).eval (fun i=>ν i.val)=t.val ν := by
  induction t generalizing k with
  | var i=>simp [termProgram,show i<k from hk,Tm.val,PR.eval]
  | op f v ih=>
    change f.eval (fun i=>(termProgram k (v i)).eval (fun j=>ν j.val)) =
      f.eval (fun i=>(v i).val ν)
    congr 1
    funext i
    exact ih i k (Nat.le_trans (leSup (fun j=>(v j).bound) i) hk)

/-- Standard semantics of the actual published term graph. -/
theorem termGraphMeaning (t : Tm) (ρ : Nat→Term) (out : Term) (a : Env) (s : SetEnv) :
    (termGraph t ρ out).holds a s ↔ t.val (fun i=>(ρ i).eval a)=out.eval a := by
  unfold termGraph termGraphAt graph
  rw [L2Logic.ofPA_holds_iff,compileCorrect,termProgramEval t t.bound (Nat.le_refl _) (fun i=>(ρ i).eval a)]

theorem evalWitnessFresh (t : Tm) (ρ : Nat→Term) (a : Env) (x v : Nat)
    (h : x∉termNames t ρ) :
    t.val (fun i=>(ρ i).eval (a.update x v))=t.val (fun i=>(ρ i).eval a) := by
  apply Tm.valAgree
  intro i hi
  exact PALogic.PATrace.eval_update_of_not_mem a (ρ i) x v (termNames_fresh t ρ x h ⟨i,hi⟩)

/-- The relational translation into the published named ACA formula
preserves the independently interpreted standard truth on every assignment. -/
theorem translatedMeaning (p : Fm) (ρ : Nat→Term) (a : Env) (s : SetEnv) :
    (translate ρ p).holds a s ↔ p.holds (fun i=>(ρ i).eval a) := by
  induction p with
  | bot=>simp [translate,L2Logic.L2.Form.bot,L2Logic.L2.Form.holds,Fm.holds,Term.eval]
  | eq t u=>
    let x:=eqWitness t u ρ
    have fresh:=eqWitness_fresh t u ρ
    change (¬∀ v,¬(eqBody t u ρ x).holds (a.update x v) s) ↔ _
    have wit (v : Nat) :
        (eqBody t u ρ x).holds (a.update x v) s ↔
        t.val (fun i=>(ρ i).eval a)=v ∧ u.val (fun i=>(ρ i).eval a)=v := by
      unfold eqBody
      rw [l2_and_holds,termGraphMeaning,termGraphMeaning]
      rw [evalWitnessFresh t ρ a x v fresh.1,evalWitnessFresh u ρ a x v fresh.2]
      simp [Term.eval,Env.update]
    constructor
    · intro h
      have hex : ∃ v,(eqBody t u ρ x).holds (a.update x v) s :=
        Classical.byContradiction (fun e=>h (fun v hv=>e ⟨v,hv⟩))
      obtain ⟨v,hv⟩:=hex
      obtain ⟨ht,hu⟩:=(wit v).mp hv
      exact ht.trans hu.symm
    · intro h hn
      apply hn (t.val (fun i=>(ρ i).eval a))
      exact (wit _).mpr ⟨rfl,h.symm⟩
  | imp p q ih jh=>simp only [translate,L2Logic.L2.Form.holds,Fm.holds,ih,jh]

#print axioms translatedMeaning
end LeanToStock
