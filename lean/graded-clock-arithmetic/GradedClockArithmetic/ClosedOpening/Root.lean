import GradedClockArithmetic.ClosedOpening.ConeOrder
import L2Logic.ACA0PAEmbedding

/-!
# The empty history and the occupied root

Search terms · empty word | initial stack | good cone transfer |
admission filtering | free parameter | fixed width

Candidate equivalence under object hypotheses transports actual
minimum statements, including the exclusion of every predecessor.
At the empty prefix the prefix condition is provable for every word.
The machine starts with the original dot and single launch instruction.
-/
set_option autoImplicit false
namespace Aperture.Graded.Port.Numerical.Root
open Aperture.Bridge Aperture.Code
open L2Logic L2Logic.ACA0.Context L2Logic.ACA0.PRWellFoundedness LogicCommon.Hilbert
open PALogic.Spec.PA (Term)
open L2Logic.Arithmetized L2Logic.Arithmetized.Relation L2Logic.Arithmetized.Cone

variable {T : L2.Form → Prop} {Γ : List L2.Form}
variable {m n H : Nat} {P : Relation (m+1)} {Q : Relation (n+1)} {L : Relation 2}
variable {ts : Fin m → Term} {us : Fin n → Term}

private theorem more {p : L2.Form} {Δ : List L2.Form} (h : D T Γ p) :
    D T (Γ ++ Δ) p := weaken h (fun _ e => List.mem_append_left _ e)

private theorem last {p : L2.Form} : D T (Γ ++ [p]) p :=
  hyp (List.mem_append_right _ (List.mem_singleton_self _))

/-- Even arithmetic predicates of different arities have the same
goodness test if they pick out exactly the same candidate codes. -/
theorem moveGood
    (same : ∀ {Δ : List L2.Form} (v : Nat), (∀ p ∈ Γ, p ∈ Δ) →
      (D T Δ (point P ts v) ↔ D T Δ (point Q us v)))
    (h : D T Γ ((good H P L).compile ts)) : D T Γ ((good H Q L).compile us) := by
  have mem {Δ : List L2.Form} (v : Nat) (incl : ∀ p ∈ Γ, p ∈ Δ) :
      D T Δ (point (member H P) ts v) ↔ D T Δ (point (member H Q) us v) := by
    rw [memberRead,memberRead,same _ incl]
  apply introImp
  have occ : D T (Γ ++ [(occupied H Q).compile us]) ((occupied H P).compile ts) := by
    apply existsCompileElimFresh (member H Q) us _ last []
    intro v _ _ _ _
    apply existsCompileIntro (member H P) ts (.var v)
    exact (mem v (fun _ p => List.mem_append_left _ (List.mem_append_left _ p))).mpr last
  apply existsCompileElimFresh (least H P L) ts _ (mp (more h) occ) []
  intro v _ _ _ _
  apply existsCompileIntro (least H Q L) us (.var v)
  let Δ := Γ ++ [(occupied H Q).compile us] ++ [point (least H P L) ts v]
  have i : ∀ p ∈ Γ, p ∈ Δ := fun _ p => List.mem_append_left _ (List.mem_append_left _ p)
  obtain ⟨hv,minimal⟩ := leastRead.mp (show D T Δ (point (least H P L) ts v) from last)
  refine leastRead.mpr ⟨(mem v i).mp hv,?_⟩
  intro Ξ j u hu
  exact minimal Ξ j u ((mem u (fun p e => j p (i p e))).mpr hu)

theorem goodIff
    (same : ∀ {Δ : List L2.Form} (v : Nat), (∀ p ∈ Γ, p ∈ Δ) →
      (D T Δ (point P ts v) ↔ D T Δ (point Q us v))) :
    D T Γ ((good H P L).compile ts) ↔ D T Γ ((good H Q L).compile us) :=
  ⟨moveGood same, moveGood (fun v i => (same v i).symm)⟩

private theorem noRestriction (f : PR 2) (v : Nat) :
    D T Γ (point (ConeForm.candidates f) (fun _ => .zero) v) ↔
    D T Γ (atCode (ConeForm.history f) v) := by
  let xs : Fin 2 → Term := args v (fun _ => .zero)
  let ys : Fin 1 → Term := args v Fin.elim0
  have read : D T Γ (.iff (graph (one (boardWordPR f) (.proj 0)) xs (.num 1))
      (graph (boardWordPR f) ys (.num 1))) := by
    apply ProgramLaws.compLaw (boardWordPR f) (fun _ => .proj 0) xs ys (.num 1)
    intro k
    exact Fin.cases (eqRefl _) (fun j => Fin.elim0 j) k
  have pref : D T Γ (graph (two ConeForm.prefixPR (.proj 1) (.proj 0)) xs (.num 1)) :=
    mp ((under T Γ).iff_mpr (ProgramLaws.twoLaw (x:=.proj 1) (y:=.proj 0) (ts:=xs)
      ConeForm.prefixPR (.num 1) (eqRefl .zero) (eqRefl (.var v)))) (ConeStep.prefixNil _)
  let K := under T Γ
  exact ⟨fun h => mp (K.iff_mp read) (mp (K.and_left _ _) h),
    fun p => K.and_intro (mp (K.iff_mpr read) p) pref⟩

theorem atEmpty (f : PR 2) (H : Nat) :
    D T Γ ((ConeForm.good f H).compile (fun _ => .zero)) ↔
    D T Γ (rootGood H (ConeForm.history f) ConeForm.earlier) :=
  goodIff (P:=ConeForm.candidates f) (Q:=ConeForm.history f)
    (ts:=fun _ => .zero) (us:=Fin.elim0) (fun v _ => noRestriction f v)

def initial : Fin 2 → Term :=
  pairTerms (.num (Graded.Code.box .dot)) (.num (Graded.Code.stack [.launch]))

/-- A closed numerical pairing instance. PA proves it for precisely the
two initial fields. The transition itself never runs on the empty word. -/
theorem emptyEndsAt (f : PR 2) :
    D T Γ ((ConeForm.endsAt f).compile (Fin.cases .zero initial)) := by
  let p : PR 3 := pair (.proj 1) (.proj 2)
  let xs : Fin 3 → Nat := Fin.cases 0 (Fin.cases (Graded.Code.box .dot)
    (Fin.cases (Graded.Code.stack [.launch]) Fin.elim0))
  have argsEq : (fun k => Term.num (xs k)) = Fin.cases (motive := fun _ => Term) .zero initial := by
    funext k
    exact Fin.cases rfl (fun j => Fin.cases rfl (fun l => Fin.cases rfl (fun a => Fin.elim0 a) l) j) k
  have h : D T Γ (graph p (fun k => .num (xs k)) (.num (p.eval xs))) :=
    lift (prNumeralDerivesACA0 p xs)
  have value : p.eval xs = stateCode start := by
    unfold p
    rw [runPair]
    rfl
  rw [value,argsEq] at h
  apply mp ((under T Γ).iff_mpr (ProgramLaws.endsAtLaw f _ _ h))
  exact Iteration.toConst (Iteration.resultEmpty f (stateCode start))

theorem fromStart (f : PR 2) (H : Nat)
    (startProof : D T Γ ((ConeForm.T f H).compile initial)) :
    D T Γ (rootGood H (ConeForm.history f) ConeForm.earlier) :=
  (atEmpty f H).mp (ConeForm.readT .zero startProof (emptyEndsAt f))

end Aperture.Graded.Port.Numerical.Root
