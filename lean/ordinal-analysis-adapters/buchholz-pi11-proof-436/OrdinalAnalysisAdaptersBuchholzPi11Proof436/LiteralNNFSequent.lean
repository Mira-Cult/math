import OrdinalAnalysisAdaptersBuchholzPi11Proof436.LiteralNNFNeg
import ParameterFreeReadersCoding.StandardAtomicRoster
import L2Logic.RelationOrdinaryInduction
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open Aperture.Bridge
open L2Logic.Arithmetized L2Logic.L2 L2Logic.ACA0.Context LogicCommon.Hilbert

def litFormula (p : PR 2) (op : PR 3) {n : Nat} (ts : Fin n→PATerm) (A : Formula) : L2Form :=
  (nnfRelation p op A n).compile ts

/-- A sequent is translated by refuting its negated formulas, in an
arbitrary finite target context and at arbitrary numerical terms. -/
def LiteralSequent (T : L2Form→Prop) (p : PR 2) (op : PR 3) (Δ : Sequent) : Prop :=
  ∀ {n : Nat} (ts : Fin n→PATerm) (Γ : List L2Form),
    (∀ A∈Δ,Deriv T Γ (.neg (litFormula p op ts A))) → Deriv T Γ Form.bot

variable {T : L2Form→Prop} {p : PR 2} {op : PR 3}
variable {Γ : List L2Form} {n : Nat} {ts : Fin n→PATerm}

theorem literalBot {P : L2Form} (h : Deriv T Γ P) (hn : Deriv T Γ (.neg P)) : Deriv T Γ Form.bot :=
  mp (mp ((under T Γ).ex_falso _ _) hn) h

theorem literalBotElim {P : L2Form} (h : Deriv T Γ Form.bot) : Deriv T Γ P :=
  mp (mp ((under T Γ).ex_falso _ _) h) (eqRefl .zero)

theorem fromFalse {P : L2Form} (h : Deriv T (Γ++[.neg P]) Form.bot) : Deriv T Γ P :=
  mp ((under T Γ).clavius P) (introImp (literalBotElim h))

theorem literalSequentExtend {Δ : Sequent} (h : ∀ A∈Δ,Deriv T Γ (.neg (litFormula p op ts A)))
    (F : L2Form) : ∀ A∈Δ,Deriv T (Γ++[F]) (.neg (litFormula p op ts A)) :=
  fun A hA=>weaken (h A hA) (fun _f hf=>List.mem_append_left _ hf)

theorem litPositive {Δ : Sequent} {A : Formula} (d : LiteralSequent T p op (A::Δ))
    (h : ∀ B∈Δ,Deriv T Γ (.neg (litFormula p op ts B))) : Deriv T Γ (litFormula p op ts A) := by
  apply fromFalse
  apply d ts
  intro B hB
  rcases List.mem_cons.mp hB with rfl|hB
  · exact hyp (by simp)
  · exact literalSequentExtend h _ B hB

theorem litDisjLeft (P Q : L2Form) : Deriv T Γ (.imp P (.imp (.neg P) Q)) := by
  apply introImp
  apply introImp
  exact mp (mp ((under T _).ex_falso P Q) (hyp (p:=.neg P) (by simp))) (hyp (p:=P) (by simp))

theorem litDisjRight (P Q : L2Form) : Deriv T Γ (.imp Q (.imp (.neg P) Q)) := by
  apply introImp
  apply introImp
  exact hyp (by simp)

theorem literalIdentity (A : Formula) : LiteralSequent T p op [A,A.neg] := by
  intro n ts Γ h
  have ha:=h A (by simp)
  have hn:=h A.neg (by simp)
  have hnn := (nnfNeg (T:=T) p op A n ts).neg.mp hn
  exact literalBot ((FormEquiv.doubleNeg _).mp hnn) ha

theorem literalConj {Δ : Sequent} {A B : Formula}
    (d : LiteralSequent T p op (A::Δ)) (e : LiteralSequent T p op (B::Δ)) :
    LiteralSequent T p op (.conj A B::Δ) := by
  intro n ts Γ h
  have tail : ∀ F∈Δ,Deriv T Γ (.neg (litFormula p op ts F)) :=
    fun F hF=>h F (List.mem_cons_of_mem _ hF)
  have a:=litPositive d tail
  have b:=litPositive e tail
  exact literalBot ((under T Γ).and_intro a b) (h (.conj A B) (by simp))

theorem literalDisj {Δ : Sequent} {A B : Formula} (r : Bool)
    (d : LiteralSequent T p op ((if r then B else A)::Δ)) :
    LiteralSequent T p op (.disj A B::Δ) := by
  intro n ts Γ h
  apply d ts
  intro F hF
  rcases List.mem_cons.mp hF with rfl|hF
  · cases r
    · exact mp ((under T Γ).contrapos (litDisjLeft (litFormula p op ts A) (litFormula p op ts B))) (h (.disj A B) (by simp))
    · exact mp ((under T Γ).contrapos (litDisjRight (litFormula p op ts A) (litFormula p op ts B))) (h (.disj A B) (by simp))
  · exact h F (List.mem_cons_of_mem _ hF)

theorem literalAll {Δ : Sequent} {A : Formula}
    (d : LiteralSequent T p op (A::Δ.map (Formula.rename Nat.succ))) :
    LiteralSequent T p op (.all A::Δ) := by
  intro n ts Γ h
  have all : Deriv T Γ (litFormula p op ts (.all A)) := by
    apply Relation.allCompileIntroFresh (nnfRelation p op A (n+1)) ts []
    intro y _ _ _
    apply litPositive d
    intro F hF
    obtain ⟨B,hB,rfl⟩:=List.mem_map.mp hF
    exact (nnfShift (T:=T) p op B ts (.var y)).neg.mp (h B (List.mem_cons_of_mem _ hB))
  exact literalBot all (h _ (by simp))

theorem literalEx {Δ : Sequent} {A : Formula} (v : NTerm)
    (d : LiteralSequent T p op (A.at v::Δ)) :
    LiteralSequent T p op (.ex A::Δ) := by
  intro n ts Γ h
  apply d ts
  intro F hF
  rcases List.mem_cons.mp hF with rfl|hF
  · have all : Deriv T Γ ((Relation.all (.neg (nnfRelation p op A (n+1)))).compile ts) :=
      (FormEquiv.doubleNeg _).mp (h (.ex A) (by simp))
    have hd:=Relation.allCompileElim (.neg (nnfRelation p op A (n+1))) ts (ntermAt ts v) all
    exact (nnfAt (T:=T) p op A ts v).neg.mp hd
  · exact h F (List.mem_cons_of_mem _ hF)

theorem literalCut {Δ : Sequent} {A : Formula}
    (d : LiteralSequent T p op (A::Δ)) (e : LiteralSequent T p op (A.neg::Δ)) :
    LiteralSequent T p op Δ := by
  intro n ts Γ h
  have a:=litPositive d h
  have b:=litPositive e h
  exact literalBot a ((nnfNeg (T:=T) p op A n ts).mp b)

#print axioms literalAll
#print axioms literalEx
#print axioms literalCut
end ParameterFreeReaders.Buchholz.ID.Candidates
