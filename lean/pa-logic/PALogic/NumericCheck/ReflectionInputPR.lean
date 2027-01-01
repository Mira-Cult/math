import PALogic.NumericCheck.PAVarsPR
import PALogic.NumericCheck.PASyntaxPR
import ArithmeticCoding.Numeric

/-! Literal source-fragment guard and sentence constructor. The free
variable test is uniform on the actual raw formula syntax and bounds its
scan by that formula's code, not an external variable roster. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
namespace PALogic.Spec.PA.NumericSyntax
open Aperture.Bridge Aperture.Code Aperture.Batch Aperture.KB
attribute [local irreducible] formHeightPR freePR

private theorem termVarBound (t : Term) (x : Nat) (h : x∈t.vars) : x≤termCode t := by
  induction t with
  | var i => simp [Term.vars] at h;subst i;exact encode_leRight _ _
  | zero => contradiction
  | succ t ih => exact Nat.le_trans (ih h) (encode_leRight _ _)
  | add t u ih jh =>
    rcases List.mem_append.mp h with h|h
    · exact Nat.le_trans (ih h) (Nat.le_trans (encode_leLeft ..) (encode_leRight ..))
    · exact Nat.le_trans (jh h) (Nat.le_trans (encode_leRight ..) (encode_leRight ..))
  | mul t u ih jh =>
    rcases List.mem_append.mp h with h|h
    · exact Nat.le_trans (ih h) (Nat.le_trans (encode_leLeft ..) (encode_leRight ..))
    · exact Nat.le_trans (jh h) (Nat.le_trans (encode_leRight ..) (encode_leRight ..))

theorem freeBound (p : Form) (x : Nat) (h : x∈p.freeVars) : x≤formCode p := by
  induction p with
  | eq t u | lt t u =>
    rcases List.mem_append.mp h with h|h
    · exact Nat.le_trans (termVarBound _ _ h) (Nat.le_trans (encode_leLeft ..) (encode_leRight ..))
    · exact Nat.le_trans (termVarBound _ _ h) (Nat.le_trans (encode_leRight ..) (encode_leRight ..))
  | imp p q ih jh =>
    rcases List.mem_append.mp h with h|h
    · exact Nat.le_trans (ih h) (Nat.le_trans (encode_leLeft ..) (encode_leRight ..))
    · exact Nat.le_trans (jh h) (Nat.le_trans (encode_leRight ..) (encode_leRight ..))
  | neg p ih => exact Nat.le_trans (ih h) (encode_leRight _ _)
  | all y p ih => exact Nat.le_trans (ih (List.mem_filter.mp h).1) (Nat.le_trans (encode_leRight ..) (encode_leRight ..))

def freeOnlyLoop : PR 2 := .recN (constant 1)
  (chooseZero (.proj 0) .zero
    (ltIf (.proj 1) (constant 2) (constant 1)
      (chooseZero (two freePR (.proj 2) (.proj 1)) (constant 1) .zero)))

theorem freeLoopStep (n c : Nat) : test freeOnlyLoop (n+1) c =
    if test freeOnlyLoop n c=0 then 0 else
      if n<2 then 1 else if test freePR c n=0 then 1 else 0 := by
  change (chooseZero (.proj (0:Fin 3)) .zero
    (ltIf (.proj 1) (constant 2) (constant 1)
      (chooseZero (two freePR (.proj 2) (.proj 1)) (constant 1) .zero))).eval
    (cons (test freeOnlyLoop n c) (cons n (cons c Fin.elim0))) = _
  simp only [runChoose,runLt,runConstant,runTwo]
  rfl

theorem freeLoopExact (n c : Nat) : test freeOnlyLoop n c=1 ↔ ∀ i<n, 2≤i → test freePR c i=0 := by
  induction n with
  | zero =>
    constructor
    · intro h i hi; omega
    · intro h; rfl
  | succ n ih =>
    have bit : test freeOnlyLoop n c=0 ∨ test freeOnlyLoop n c=1 := by
      cases n with
      | zero => exact .inr rfl
      | succ n =>
        rw [freeLoopStep]
        split
        · exact .inl rfl
        · split
          · exact .inr rfl
          · split <;> simp
    rw [freeLoopStep]
    constructor
    · intro h i hi htwo
      have hb : test freeOnlyLoop n c=1 := by
        rcases bit with e|e
        · rw [e] at h;contradiction
        · exact e
      by_cases e : i=n
      · subst i
        simp [hb,show ¬n<2 by omega] at h
        exact h
      · exact ih.mp hb i (by omega) htwo
    · intro h
      have hb := ih.mpr (fun i hi => h i (by omega))
      rw [hb]
      by_cases htwo : n<2
      · simp [htwo]
      · have he := h n (Nat.lt_succ_self _) (by omega)
        simp [htwo,he]

def freeOnlyPR : PR 1 := two freeOnlyLoop (inc (.proj 0)) (.proj 0)

theorem freeOnlyExact (p : Form) : unary freeOnlyPR (formCode p)=1 ↔ ∀ i∈p.freeVars, i=0 ∨ i=1 := by
  unfold unary freeOnlyPR
  rw [runTwo,runInc]
  change test freeOnlyLoop (formCode p+1) (formCode p)=1 ↔ _
  rw [freeLoopExact]
  constructor
  · intro h i hi
    by_cases ho : i=0 ∨ i=1
    · exact ho
    · have he := h i (Nat.lt_succ_of_le (freeBound _ _ hi)) (by omega)
      exact False.elim ((freeNonzero _ _).mpr hi he)
  · intro h i hi htwo
    by_cases he : test freePR (formCode p) i=0
    · exact he
    · have hi' := (freeNonzero _ _).mp he
      have := h i hi'
      omega

private def rawSentence (b : PR 1) : PR 1 :=
  Aperture.Code.pair (constant 5) (Aperture.Code.pair .zero
    (Aperture.Code.pair (constant 4) (Aperture.Code.pair (constant 5)
      (Aperture.Code.pair (constant 1) (Aperture.Code.pair (constant 4) b)))))

def sentencePR : PR 1 :=
  let raw := rawSentence (one second (.proj 0))
  Aperture.Code.pair (one formHeightPR raw) raw

theorem sentenceExact (b : Form) : unary sentencePR (encodeFormula b)=encodeFormula (.all 0 (.ex 1 b)) := by
  have h : unary (rawSentence (one second (.proj 0))) (encodeFormula b)=formCode (.all 0 (.ex 1 b)) := by
    unfold unary rawSentence
    simp only [runPair,runConstant,runOne,runSecond]
    change Aperture.Batch.encode 5 (Aperture.Batch.encode 0 (Aperture.Batch.encode 4 (Aperture.Batch.encode 5 (Aperture.Batch.encode 1 (Aperture.Batch.encode 4 (decode (encodeFormula b)).2))))) = _
    rw [encodeFormula,decoded]
    rfl
  change (Aperture.Code.pair (one formHeightPR (rawSentence (one second (.proj 0)))) (rawSentence (one second (.proj 0)))).eval (cons (encodeFormula b) Fin.elim0) = _
  rw [runPair,runOne]
  change Aperture.Batch.encode (unary formHeightPR (unary (rawSentence (one second (.proj 0))) (encodeFormula b))) (unary (rawSentence (one second (.proj 0))) (encodeFormula b)) = _
  rw [h,formHeightExact]
  rfl

#print axioms freeOnlyExact
#print axioms sentenceExact
end PALogic.Spec.PA.NumericSyntax
