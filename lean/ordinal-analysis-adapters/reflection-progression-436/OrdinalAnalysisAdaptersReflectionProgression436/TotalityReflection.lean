import OrdinalAnalysisAdaptersGoodsteinMathlib436.LiteralSourceVerifier
import OrdinalAnalysis.ReflectionGrowth
import L2Logic.ACA0Context
import L2Logic.PAEmbedding
import PALogic.PRScope

/-! Canonical iteration of uniform arithmetic program-totality reflection
over the actual ACA0 Hilbert proof calculus and its literal PR checker.
The extra axiom is one closed PA sentence. The checker is independent
of truth; the statement below reflects exactly the program-totality
sentence family printed by the existing universal-machine ABI. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace OrdinalProperties.Goodstein.Coded.ReflectionIteration
open OrdinalAnalysis PALogic.Spec.PA PALogic.PRRepresentation PALogic.PATrace
open L2Logic L2Logic.CodedOmega L2Logic.CodedOmega.Literal
open Aperture.Bridge Aperture.Code
open L2Logic.ACA0 (Derives)

abbrev obj (p : Form) : L2.Form := L2.ofPA p
def axioms (p : Form) (q : L2.Form) : Prop := q = obj p
def checker (p : Form) (q : L2.Form) : Bool := decide (q = obj p)
theorem checkerExact (p : Form) (q : L2.Form) : checker p q = true ↔ axioms p q := by
  simp [checker,axioms]

def certVerifier (p : Form) (d : PR 3) (e n : Nat) : Bool :=
  L2Logic.ACA0.Certificate.checkNat (checker p) n (obj (programTotality d e))

def verifierArgs (p : Form) (d : PR 3) : Fin 3 → PR 2 :=
  Fin.cases (constant (formCode (obj p)))
    (Fin.cases (.proj 1) (Fin.cases (one (totalityCodeFamily d).program (.proj 0)) Fin.elim0))

def verifier (p : Form) (d : PR 3) : PR 2 := .comp checkRawLiteral (verifierArgs p d)

theorem verifierExact (p : Form) (d : PR 3) (e n : Nat) :
    test (verifier p d) e n = bit (certVerifier p d e n) := by
  rw [verifier,test,PR.eval.eq_4]
  have h : (fun i=>(verifierArgs p d i).eval (cons e (cons n Fin.elim0))) =
      cons (formCode (obj p)) (cons n (cons (formCode (obj (programTotality d e))) Fin.elim0)) := by
    funext i
    refine Fin.cases ?_ (fun j=>Fin.cases ?_ (fun k=>Fin.cases ?_ (fun l=>Fin.elim0 l) k) j) i
    · simp [verifierArgs,runConstant]
    · rfl
    · rw [verifierArgs,Fin.cases_succ,Fin.cases_succ,Fin.cases_zero,runOne]
      exact (totalityCodeFamily d).exact e
  rw [h]
  exact checkRawLiteralCertificate (obj p) (obj (programTotality d e)) n

theorem proofExact (p : Form) (d : PR 3) (e : Nat) :
    Derives (axioms p) (obj (programTotality d e)) ↔
      ∃ n, test (verifier p d) e n = 1 := by
  constructor
  · intro h
    obtain ⟨c,hc⟩ := L2Logic.ACA0.Certificate.acceptsComplete (checkerExact p) h
    refine ⟨c.encode,?_⟩
    rw [verifierExact]
    have h' : certVerifier p d e c.encode = true :=
      (L2Logic.ACA0.Certificate.checkNatExact (checkerExact p) _ _).mpr ⟨c,rfl,hc⟩
    rw [h']; rfl
  · rintro ⟨n,h⟩
    rw [verifierExact] at h
    have h' : certVerifier p d e n = true := by
      cases eq : certVerifier p d e n <;> simp [eq,bit] at h ⊢
    obtain ⟨c,_,hc⟩ := (L2Logic.ACA0.Certificate.checkNatExact (checkerExact p) n _).mp h'
    exact L2Logic.ACA0.Certificate.acceptsSound (checkerExact p) hc

attribute [local irreducible] verifier

def reflectionPA (p : Form) (d : PR 3) : Form :=
  .all 0 (.all 1 (.imp
    (compile (verifier p d) (v2 (.var 0) (.var 1)) (.num 1))
    (.all 2 (.ex 3 (compile d (v3 (.var 0) (.var 2) (.var 3)) (.num 1))))))

def fragment (d : PR 3) (f : L2.Form) : Prop := ∃ e, f = obj (programTotality d e)

theorem reflectionPAExact (p : Form) (d : PR 3) (env : Env) :
    (reflectionPA p d).holds env ↔
      ∀ e n, test (verifier p d) e n = 1 → ∀ x, ∃ k, d.eval (v3 e x k) = 1 := by
  change (∀ e n, (compile (verifier p d) (v2 (.var 0) (.var 1)) (.num 1)).holds
    ((env.update 0 e).update 1 n) → ∀ x, (Form.ex 3 (compile d (v3 (.var 0) (.var 2) (.var 3)) (.num 1))).holds
    (((env.update 0 e).update 1 n).update 2 x)) ↔ _
  apply forall_congr' fun e => forall_congr' fun n => ?_
  apply imp_congr
  · rw [compileCorrect,eval_num]
    have he : (fun i => (v2 (Term.var 0) (Term.var 1) i).eval ((env.update 0 e).update 1 n)) =
        v2 e n := by
      funext i
      exact Fin.cases rfl (fun j=>Fin.cases rfl (fun z=>Fin.elim0 z) j) i
    rw [he]
    unfold test
    have ev : v2 e n = cons e (cons n Fin.elim0) := by
      funext i
      exact Fin.cases rfl (fun j=>Fin.cases rfl (fun z=>Fin.elim0 z) j) i
    rw [ev]
  · apply forall_congr' fun x => ?_
    rw [ex_holds]
    apply exists_congr fun k => ?_
    rw [compileCorrect,eval_num]
    have he : (fun i => (v3 (Term.var 0) (Term.var 2) (Term.var 3) i).eval
      ((((env.update 0 e).update 1 n).update 2 x).update 3 k)) = v3 e x k := by
      funext i
      exact Fin.cases rfl (fun j=>Fin.cases rfl (fun l=>Fin.cases rfl (fun z=>Fin.elim0 z) l) j) i
    rw [he]

theorem programMeaning (d : PR 3) (e : Nat) (env : Env) :
    (programTotality d e).holds env ↔ ∀ x, ∃ k, d.eval (v3 e x k) = 1 := by
  change (∀ x, (Form.ex 1 (compile d (v3 (.num e) (.var 0) (.var 1)) (.num 1))).holds
    (env.update 0 x)) ↔ _
  apply forall_congr' fun x => ?_
  rw [ex_holds]
  apply exists_congr fun k => ?_
  rw [compileCorrect]
  simp only [eval_num]
  have he : (fun i => (v3 (Term.num e) (Term.var 0) (Term.var 1) i).eval ((env.update 0 x).update 1 k)) = v3 e x k := by
    funext i
    refine Fin.cases ?_ (fun j=>Fin.cases ?_ (fun l=>Fin.cases ?_ (fun z=>Fin.elim0 z) l) j) i
    · exact eval_num _ e
    · rfl
    · rfl
  rw [he]

theorem reflectionMeaning (p : Form) (d : PR 3) :
    L2.SentenceTrue (obj (reflectionPA p d)) ↔
      UniformReflection (Derives (axioms p)) (fragment d) L2.SentenceTrue := by
  rw [ofPA_sentenceTrue_iff]
  constructor
  · intro ht f hf pf
    obtain ⟨e,rfl⟩ := hf
    obtain ⟨n,hn⟩ := (proofExact p d e).mp pf
    apply (ofPA_sentenceTrue_iff _).mpr
    intro env
    exact (programMeaning d e env).mpr ((reflectionPAExact p d env).mp (ht env) e n hn)
  · intro h env
    apply (reflectionPAExact p d env).mpr
    intro e n hn
    have pf := (proofExact p d e).mpr ⟨n,hn⟩
    have tr := h (obj (programTotality d e)) ⟨e,rfl⟩ pf
    exact (programMeaning d e env).mp ((ofPA_sentenceTrue_iff _).mp tr env)

def stage (d : PR 3) : Nat → Form
  | 0 => .eq .zero .zero
  | n+1 => .and (stage d n) (reflectionPA (stage d n) d)

def provable (d : PR 3) (n : Nat) := Derives (axioms (stage d n))
def reflection (d : PR 3) (n : Nat) : L2.Form := obj (reflectionPA (stage d n) d)

theorem promoteExtra {p q : Form} (h : Derives (axioms q) (obj p)) :
    ∀ f, Derives (axioms p) f → Derives (axioms q) f := by
  intro f h'
  induction h' with
  | ax hf => exact .ax hf
  | extra hf => exact hf.symm ▸ h
  | mp _ _ ih jh => exact .mp ih jh
  | gen0 x _ ih => exact .gen0 x ih
  | gen1 x _ ih => exact .gen1 x ih

theorem extendNext (d : PR 3) (n : Nat) :
    ∀ f, provable d n f → provable d (n+1) f := by
  apply promoteExtra
  let T := axioms (stage d (n+1))
  have t : Derives T (obj (stage d (n+1))) := .extra rfl
  exact .mp (LogicCommon.Hilbert.and_left (L2Logic.ACA0.Context.hilbert T)
    (obj (stage d n)) (reflection d n)) t

theorem reflectsNext (d : PR 3) (n : Nat) : provable d (n+1) (reflection d n) := by
  let T := axioms (stage d (n+1))
  have t : Derives T (obj (stage d (n+1))) := .extra rfl
  exact .mp (LogicCommon.Hilbert.and_right (L2Logic.ACA0.Context.hilbert T)
    (obj (stage d n)) (reflection d n)) t

theorem extension (d : PR 3) {i j : Nat} (h : i ≤ j) :
    ∀ f, provable d i f → provable d j f := by
  induction h with
  | refl => exact fun _ hf => hf
  | step _ ih => exact fun f hf => extendNext d _ f (ih f hf)

theorem progression (d : PR 3) :
    Capability.Strength.ReflectionProgression Nat.lt (provable d) (fragment d)
      L2.SentenceTrue (reflection d) where
  meaning n := reflectionMeaning (stage d n) d
  monotone _ _ h := extension d (Nat.le_of_lt h)
  promotes i _j h := extension d h _ (reflectsNext d i)

/-- Base stage is exactly actual ACA0, because its extra axiom is the
already derivable reflexive numerical equation. -/
theorem baseExact (d : PR 3) (f : L2.Form) :
    provable d 0 f ↔ Derives (fun _ => False) f := by
  constructor
  · intro h
    change Derives (axioms (stage d 0)) f at h
    induction h with
    | ax hf => exact .ax hf
    | extra hf =>
      change _ = obj (stage d 0) at hf
      rw [hf]; exact .ax (.eqRefl .zero)
    | mp _ _ ih jh => exact .mp ih jh
    | gen0 x _ ih => exact .gen0 x ih
    | gen1 x _ ih => exact .gen1 x ih
  · intro h
    induction h with
    | ax hf => exact .ax hf
    | extra hf => exact False.elim hf
    | mp _ _ ih jh => exact .mp ih jh
    | gen0 x _ ih => exact .gen0 x ih
    | gen1 x _ ih => exact .gen1 x ih

/-- Later original object proofs have actual accepted numerical
certificates. This is witness existence, not a uniform source printer. -/
theorem acceptedPromotion (d : PR 3) (i j : Nat) (h : i < j) :
    ∃ c, step3 checkRawLiteral (formCode (obj (stage d j))) c
      (formCode (reflection d i)) = 1 := by
  have proof := (progression d).promotes i j h
  obtain ⟨c,hc⟩ := L2Logic.ACA0.Certificate.acceptsComplete (checkerExact (stage d j)) proof
  refine ⟨c.encode,?_⟩
  rw [checkRawLiteralCertificate]
  have h' : L2Logic.ACA0.Certificate.checkNat (checker (stage d j)) c.encode (reflection d i) = true :=
    (L2Logic.ACA0.Certificate.checkNatExact (checkerExact (stage d j)) _ _).mpr ⟨c,rfl,hc⟩
  change bit (L2Logic.ACA0.Certificate.checkNat (checker (stage d j)) c.encode (reflection d i)) = 1
  rw [h']; rfl

#print axioms baseExact
#print axioms acceptedPromotion

#print axioms verifierExact
#print axioms proofExact
#print axioms reflectionMeaning
#print axioms extendNext
#print axioms reflectsNext
#print axioms progression
end OrdinalProperties.Goodstein.Coded.ReflectionIteration
