import PrimitiveDescent.Internal.PRDescentReviewGrammar
import PrimitiveDescent.Internal.PRDescentReviewEvaluator
import PrimitiveDescent.Internal.PRDescentReviewScanCore

/-! One primitive-recursive checker for every raw input. The number 1 means
    the empty sequent, never merely that parsing or inference succeeded. -/
namespace DescentReview.Q
open Z3Source Aperture.Batch Aperture.KB
open Aperture.Graded.PrimitiveDescent.Walk
open Aperture.Code (E unary left right pair constant inc eqIf ltIf chooseZero one two pred
  hd tl sub add entry consCode iterate loop runTwo runIterate constEq)

open Aperture.Code (bit)
/-- The first parameter of checkAt counts sorts, so PA also has a test. -/
def checkAt (k x : E) :=
  eqIf (via normProof x) x (inferAt (emptyCtx k) x) fail

theorem checkAt_ok (k x : E) (z : Nat) :
    unary (checkAt k x) z = ans ((Read.parse (unary x z)).bind (infer (Ctx.empty (unary k z)))) := by
  rw [checkAt,Aperture.Code.ifEq,oneE,normProof_ok _ (_+1) (Nat.lt_succ_self _),Read.parse]
  split
  · rename_i h
    exact inferAt_ok (emptyCtx_ok k z) h.symm
  · rfl

/-- The family of native comparators starts at two sorts. -/
def check (g x : E) := checkAt (inc (inc g)) x
theorem check_ok (g x : E) (z : Nat) :
    unary (check g x) z = ans (Read.check (unary g z) (unary x z)) := by
  rw [check,checkAt_ok,Aperture.Code.incEq,Aperture.Code.incEq];rfl

def accepts (g x : E) (s : Seq) := eqIf (check g x) (inc (seqLit s)) (constant 1) fail

theorem accepts_ok (g x : E) (s : Seq) (z : Nat) :
    unary (accepts g x s) z = if Read.check (unary g z) (unary x z) = some s then 1 else 0 := by
  rw [accepts,Aperture.Code.ifEq,check_ok]
  cases Read.check (unary g z) (unary x z) <;>
    simp only [clock_code,ans,Option.some.injEq,Nat.zero_ne_add_one,
      Nat.succ.injEq,reduceCtorEq,sameSeq,ite_false]

theorem accepts_iff (g x : E) (s : Seq) (z : Nat) :
    unary (accepts g x s) z = 1 ↔ Read.check (unary g z) (unary x z) = some s := by
  rw [accepts_ok];split <;> simp_all

def uniformFor (s : Seq) := accepts (left arg) (right arg) s
def fixedFor (s : Seq) := accepts fail arg s
def omegaFor (s : Seq) := accepts Scan.grade arg s
theorem uniformFor_ok (x : Nat) (s : Seq) :
    unary (uniformFor s) x = 1 ↔ Read.checkRaw x = some s := by
  simp only [uniformFor,accepts_iff,clock_code,Read.checkRaw]
theorem fixedFor_ok (x : Nat) (s : Seq) :
    unary (fixedFor s) x = 1 ↔ Read.check 0 x = some s := by
  simp only [fixedFor,accepts_iff,clock_code]
theorem omegaFor_ok (x : Nat) (s : Seq) :
    unary (omegaFor s) x = 1 ↔ checkOmega x = some s := by
  simp only [omegaFor,accepts_iff,argE,Scan.least,Nat.le_refl,and_true]

def uniform : E := uniformFor ⟨[],[]⟩
def fixed : E := fixedFor ⟨[],[]⟩
def omega : E := omegaFor ⟨[],[]⟩

theorem uniform_ok (x : Nat) : unary uniform x = 1 ↔ Read.checkRaw x = some ⟨[],[]⟩ :=
  uniformFor_ok x _
theorem fixed_ok (x : Nat) : unary fixed x = 1 ↔ Read.check 0 x = some ⟨[],[]⟩ :=
  fixedFor_ok x _
theorem omega_ok (x : Nat) : unary omega x = 1 ↔ checkOmega x = some ⟨[],[]⟩ :=
  omegaFor_ok x _

theorem paired_ok (g : Nat) (p : Pf) :
    unary uniform (input g p) = 1 ↔ infer (Ctx.empty (g+2)) p = some ⟨[],[]⟩ := by
  rw [uniform_ok,Read.checkRaw,input,decoded,Read.check,(Read.parse_ok p _).mpr rfl];rfl

theorem uniform_char (x : Nat) : unary uniform x = 1 ↔
    ∃ g p, input g p = x ∧ infer (Ctx.empty (g+2)) p = some ⟨[],[]⟩ :=
  (uniform_ok x).trans (Read.raw_ok _ _)
theorem fixed_char (x : Nat) : unary fixed x = 1 ↔
    ∃ p, proof p = x ∧ infer (Ctx.empty 2) p = some ⟨[],[]⟩ :=
  (fixed_ok x).trans (Read.check_ok _ _ _)
theorem omega_char (x : Nat) : unary omega x = 1 ↔
    ∃ p, proof p = x ∧ ∃ k, infer (Ctx.empty k) p = some ⟨[],[]⟩ :=
  (omega_ok x).trans (DescentReview.omega_ok _ _)

#print axioms checkAt_ok
#print axioms accepts_ok
#print axioms paired_ok
#print axioms uniform_char
#print axioms fixed_char
#print axioms omega_char
end DescentReview.Q
