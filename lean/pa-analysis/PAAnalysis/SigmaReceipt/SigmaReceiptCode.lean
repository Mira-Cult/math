import PAAnalysis.SigmaReceipt.SigmaEnvironment

/-! Finite numerical truth receipts for the exact original PA Σ₁
fragment. Syntax-only nodes establish the unused disjunct and the
vacuous bounded-all body without manufacturing a truth witness. -/
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.NumericSyntax.SigmaReceipt
open Aperture.Code Aperture.Bridge Aperture.Batch Aperture.KB
open Aperture.Code.BoundedReceiptGuard

/-- Receipt node: rule tag, truth-request bit, raw formula, packed
numeral environment, rule-specific payload. -/
def node (k m f e p : Nat) : Nat := encode k (encode m (encode f (encode e p)))
def tag (r : E) : E := F r
def mode (r : E) : E := F (T r)
def form (r : E) : E := F (T (T r))
def env (r : E) : E := F (T (T (T r)))
def payload (r : E) : E := T (T (T (T r)))
@[simp] theorem runTag (k m f e p : Nat) : unary (tag I) (node k m f e p)=k := by simp [tag,node,decoded]
@[simp] theorem runMode (k m f e p : Nat) : unary (mode I) (node k m f e p)=m := by simp [mode,node,decoded]
@[simp] theorem runForm (k m f e p : Nat) : unary (form I) (node k m f e p)=f := by simp [form,node,decoded]
@[simp] theorem runEnv (k m f e p : Nat) : unary (env I) (node k m f e p)=e := by simp [env,node,decoded]
@[simp] theorem runPayload (k m f e p : Nat) : unary (payload I) (node k m f e p)=p := by simp [payload,node,decoded]

theorem nodeExpand (r : Nat) : node (unary (tag I) r) (unary (mode I) r) (unary (form I) r) (unary (env I) r) (unary (payload I) r)=r := by
  simp [node,tag,mode,form,env,payload,encoded]

def atom (k : Nat) (a b : E) : E := P (C k) (P a b)
def neg (a : E) : E := P (C 4) a
def implies (a b : E) : E := P (C 3) (P a b)
def forallE (x a : E) : E := P (C 5) (P x a)
def andE (a b : E) : E := neg (implies a (neg b))
def orE (a b : E) : E := implies (neg a) b
def existsE (x a : E) : E := neg (forallE x (neg a))
def boundedE (x b a : E) : E := forallE x (implies (atom 1 (P (C 0) x) b) a)

def termOK (a : E) : G := .less (C 0) (one termHeightPR a)
def value (a e : E) : E := two termEvalPR a e

def truth (r e : E) : G := both [.equal (mode r) (C 1),.equal (env r) e]
def unlessSyntax (g : G) : G := .either (.equal (mode I) (C 0)) g

def atomic (k : Nat) (isLt isNeg : Bool) : G :=
  let a := F (payload I)
  let b := T (payload I)
  let q := atom (if isLt then 1 else 0) a b
  let u := value a (env I)
  let v := value b (env I)
  let ok := if isLt then if isNeg then .less v (incE u) else .less u v
      else if isNeg then .either (.less u v) (.less v u) else .equal u v
  both [.equal (tag I) (C k),.equal (form I) (if isNeg then neg q else q),termOK a,termOK b,unlessSyntax ok]

def binary (k : Nat) (disj : Bool) : G :=
  let a := F (payload I)
  let b := T (payload I)
  let left := truth a (env I)
  let right := truth b (env I)
  both [.equal (tag I) (C k),.prior a,.prior b,
    .equal (form I) (if disj then orE (form a) (form b) else andE (form a) (form b)),
    unlessSyntax (if disj then .either left right else .both left right)]

def existential : G :=
  let x := F (payload I)
  let v := F (T (payload I))
  let a := T (T (payload I))
  both [.equal (tag I) (C 6),.prior a,.equal (form I) (existsE x (form a)),
    unlessSyntax (.both (.equal (mode a) (C 1)) (envCheck x v (env I) (env a)))]

def universal : G :=
  let x := F (payload I)
  let b := F (T (payload I))
  let a := F (T (T (payload I)))
  let rows := T (T (T (payload I)))
  let bound := value b (env I)
  let child := get (F I) (up rows)
  both [.equal (tag I) (C 7),termOK b,.equal (two varPR b x) (C 0),.prior a,
    .equal (form I) (boundedE x b (form a)),
    unlessSyntax (.both (.equal (len rows) bound)
      (.all bound (both [.prior child,.equal (mode child) (C 1),.equal (form child) (up (form a)),
        envCheck (up x) (F I) (up (env I)) (env child)])))]

def guard : G := .both (.less (mode I) (C 2))
  (either [atomic 0 false false,atomic 1 true false,atomic 2 false true,atomic 3 true true,
    binary 4 false,binary 5 true,existential,universal])

def checkPR : PR 1 := guard.accepts

theorem checkLocal (r : Nat) : unary checkPR r=1 ↔ guard.holds (fun j=>unary checkPR j=1) I r :=
  guard.acceptsLocal r

/-- Top-level verifier requires the canonical original formula code and
exact original environment, not merely a well-formed receipt. -/
def verifyPR : PR 3 :=
  let f := PR.proj (0:Fin 3)
  let e := PR.proj (1:Fin 3)
  let r := PR.proj (2:Fin 3)
  let m := one (mode I) r
  let code := one (form I) r
  eqIf (one formValidPR f) (constant 1)
    (eqIf m (constant 1) (eqIf code (one second f)
      (eqIf (one (env I) r) e (one checkPR r) .zero) .zero) .zero) .zero

def test3 (p : PR 3) (a b c : Nat) : Nat := p.eval (cons a (cons b (cons c Fin.elim0)))

theorem verifyExact (f e r : Nat) : test3 verifyPR f e r=1 ↔
    (∃ q : Form,encodeFormula q=f) ∧ unary (mode I) r=1 ∧
      unary (form I) r=(decode f).2 ∧ unary (env I) r=e ∧ unary checkPR r=1 := by
  unfold verifyPR test3
  simp only [runEq,runOne,runConstant,runSecond]
  change (if unary formValidPR f=1 then if unary (mode I) r=1 then
    if unary (form I) r=(decode f).2 then if unary (env I) r=e then unary checkPR r else 0 else 0 else 0 else 0)=1 ↔ _
  rw [←formValidExact]
  by_cases a:unary formValidPR f=1 <;> by_cases b:unary (mode I) r=1 <;>
    by_cases c:unary (form I) r=(decode f).2 <;> by_cases d:unary (env I) r=e <;> simp [a,b,c,d]

#print axioms checkLocal
#print axioms verifyExact
end PALogic.Spec.PA.NumericSyntax.SigmaReceipt
