import GradedClockACAProof.ModelBuildRules
import GradedClockACAProof.ModelWire

/-! Actual Seal and Replay continuation lemmas. The full-level
operand obtains its payload from arithmetic comprehension, and
Replay uses the current zero-slot payload rather than a new guess. -/
set_option autoImplicit false
namespace Aperture.Graded.Port.Numerical.ModelBuildConsume
open Aperture.PRA Aperture.PRA.Packed Aperture.Bridge
open Aperture.Graded.ArrowFloor.Arithmetic Aperture.Graded.ArrowFloor.Model
open L2Logic L2Logic.ACA0.ArithmeticHenkin
open ModelValue ModelGuard ModelControl ModelTypedPool ModelBuildRules
open ModelWire ModelWireControl
open scoped Aperture.PRA.Packed
variable {M : Type} [Aperture.PRA.Ops M] [Aperture.PRA.Model M]
variable {B : Nat → M → Prop} {T : M → M → Prop} {n d : Nat}

def FoldSound (B : Nat → M → Prop) (T : M → M → Prop) (n d : Nat) : Prop :=
  ∀ a,Fold.bodyOK d a→∀ U x r,Value B T n d U (.fold a) x r →
    Value B T n d U (.closed a) x r

theorem bodyFacts (f b : Form) (hf : Supported d f) (body : f.body=some b) :
    b.fits 1 ∧ Supported d b := by
  cases f with
  | closed a =>
    simp only [Form.body,Option.some.injEq] at body
    subst b
    exact hf
  | fold a =>
    simp only [Form.body,Option.some.injEq] at body
    subst b
    exact ⟨hf.2.1,plainSupported _ _ hf.1⟩
  | _ => contradiction

omit [Model M] in
theorem openLaw (base : Bool) (U : Nat → Nat) (r x : M) (f b : Form)
    (ok : Supported d f) (body : f.body=some b)
    (sound : base=false→FoldSound B T n d) (h : Sem B T n d base U r f x) :
    Value B T n d U (.closed b) x r := by
  cases f with
  | closed a =>
    simp only [Form.body,Option.some.injEq] at body
    subst b; exact h
  | fold a =>
    simp only [Form.body,Option.some.injEq] at body
    subst b
    cases base with
    | true => exact h
    | false => exact sound rfl a ok U x r h
  | _ => contradiction

theorem readEq (base : Bool) (a : Form) (h : base=true→a.plain) :
    readForm base a = a := by
  cases base with
  | false => exact falseRead a
  | true => exact plainRead true a (h rfl)

omit [Model M] in
theorem sameClosedMatch (a : Form) (fit : a.fits 1) (ok : Supported d a)
    (U V : Nat → Nat) (same : U 0=V 0) (m dir r s : M)
    (map : linkAt dir Z m r = S s) (slot : linkAt dir Z m Z = O) :
    Match B d m dir r s U V a a := by
  induction a with
  | out => exact .out map
  | slot i =>
    have hi : i<1 := by simpa [Form.fits] using fit
    have : i=0 := by omega
    subst i
    exact .slot 0 0 slot (fun _=>by rw [same])
  | arr a b ih jh =>
    simp only [Form.fits,Bool.and_eq_true] at fit
    exact .arr (ih fit.1 ok.1) (jh fit.2 ok.2)
  | closed a => exact .closed _ map ok.1 ok.2
  | fold a => exact .fold _ map ok

theorem gapLiteral (z : Nat) : (lit (Graded.Code.link (Graded.gap z)) : M) = gapAt (lit z) := by
  have h := ModelBuild.unaryLit (M:=M) (Graded.Code.gapCode (.proj 0)) z
  rw [Graded.Code.gapExact] at h
  rw [show Aperture.Code.unary (.proj 0) z = z from rfl] at h
  unfold at1 at h
  rw [gapAtE,Equations.proj] at h
  exact h.symm

variable {Θ : L2.Form → Prop} (Dg : SetDiagram Θ)
local notation "Db" => Dg.toLogicalDiagram
local notation "N" => Number Db
local notation "B₀" => predicateAssignment Db
local notation "Truth[" n "," d "," H "]" => ModelLogical.Rel B₀ (ConeForm.T (boardNextPR n d) H)

theorem sealResult (n d H : Nat) (q : Plan) (f a b : Form) (U : Nat → Nat)
    (body : f.body=some b) (valid : (q.child f).valid n d = true)
    (sealOK : q.canSeal n d f a b = true) (height : b.wire.height ≤ d)
    (mask : q.base=true→q.goal.plain)
    (tables : ∀ l ∈ Layers.tower n d H n,Dg.Has l.setup)
    (sound : letI := numberOps Db; q.base=false→FoldSound B₀ (Truth[n,d,H]) n d)
    (x k : N)
    (hx : letI := numberOps Db; Sem B₀ (Truth[n,d,H]) n d q.base U (lit q.depth) f x)
    (hk : letI := numberOps Db; ∀ y,Sem B₀ (Truth[n,d,H]) n d q.base U (lit q.depth) q.goal y → Truth[n,d,H] y k) :
    letI := numberOps Db
    Truth[n,d,H] x (put 5 Z (consN (wireOp ⟨d,b.wire,height⟩ Z Z) k)) := by
  letI := numberOps Db
  letI := numberModel Db
  let C := closedCone Dg n d H
  have hf : Supported d f := goalSupport (q.child f) valid
  obtain ⟨fit,ok⟩ := bodyFacts f b hf body
  simp only [Plan.canSeal,Bool.and_eq_true,decide_eq_true_eq] at sealOK
  obtain ⟨⟨check,inside⟩,goal⟩ := sealOK
  obtain ⟨afit,alev,ah⟩ := Form.checked.mp check
  have check' : a.check n (max d 2) q.depth := Form.checked.mpr ⟨afit,alev,by omega⟩
  have ao := supportedCheck d n q.depth a check'
  obtain ⟨Y,same⟩ := namedValue Dg n d H a n q.depth U check' tables (lit q.depth)
  have hL := openLaw q.base U (lit q.depth) x f b hf body sound hx
  apply unpackOpen C
  have guarded := protectValue C (.closed b) ⟨fit,ok⟩ U (lit q.depth) x hL
  change Truth[n,d,H] (protect (lit d) x)
    (consN (pairN (lit 4) Z) (consN (wireOp ⟨d,b.wire,height⟩ Z Z) k))
  rw [←openingCode]
  apply guarded Y
  intro y hy
  have corr := plugCorr (B:=B₀) (T:=Truth[n,d,H]) (n:=n) b a fit ok ao (fun _=>Y) U (lit q.depth) same
  apply (wireValue C b (Form.plug a b) ⟨d,b.wire,height⟩ (fun _=>Y) U Z (S (lit q.depth))
    (lit q.depth) corr (Nat.le_refl _) ).1 y hy
  intro w hw
  apply hk
  unfold Sem
  rw [readEq _ _ mask,goal]
  exact hw

theorem replayResult (n d H : Nat) (q : Plan) (f b : Form) (U : Nat → Nat)
    (body : f.body=some b) (valid : (q.child f).valid n d = true)
    (replayOK : q.canReplay f b = true) (mask : q.base=true→q.goal.plain)
    (sound : letI := numberOps Db; q.base=false→FoldSound B₀ (Truth[n,d,H]) n d)
    (x k : N)
    (hx : letI := numberOps Db; Sem B₀ (Truth[n,d,H]) n d q.base U (lit q.depth) f x)
    (hk : letI := numberOps Db; ∀ y,Sem B₀ (Truth[n,d,H]) n d q.base U (lit q.depth) q.goal y → Truth[n,d,H] y k) :
    letI := numberOps Db
    Truth[n,d,H] x (put 5 Z (put 6 (pairN (lit d) (pairN (lit (Graded.Code.link (Graded.gap 1))) O)) k)) := by
  letI := numberOps Db
  letI := numberModel Db
  let C := closedCone Dg n d H
  have hf : Supported d f := goalSupport (q.child f) valid
  obtain ⟨fit,ok⟩ := bodyFacts f b hf body
  simp only [Plan.canReplay,Bool.and_eq_true,decide_eq_true_eq] at replayOK
  obtain ⟨⟨positive,_⟩,goal⟩:=replayOK
  have hL := openLaw q.base U (lit q.depth) x f b hf body sound hx
  apply unpackOpen C
  have guarded := protectValue C (.closed b) ⟨fit,ok⟩ U (lit q.depth) x hL
  change Truth[n,d,H] (protect (lit d) x) (consN (pairN (lit 4) Z)
    (put 6 (pairN (lit d) (pairN (lit (Graded.Code.link (Graded.gap 1))) O)) k))
  rw [←openingCode]
  apply guarded (U 0)
  intro y hy
  rw [gapLiteral 1]
  apply transportT C
  apply hk
  unfold Sem
  rw [readEq _ _ mask,goal]
  have map : linkAt (O:N) Z (gapAt (lit 1)) (S (lit q.depth)) = S (lit q.depth) := by
    apply Physical.gapBackward _ _ _ _ Physical.oneNonzero
    exact leSucc (ltLit positive)
  have slot : linkAt (O:N) Z (gapAt (lit 1)) Z = O :=
    Physical.gapBelow _ _ _ _ (leSucc (leZ (Z:N)))
  exact guardValue C b b (fun _=>U 0) U _ O (S (lit q.depth)) (lit q.depth) (lit d) y
    (sameClosedMatch b fit ok (fun _=>U 0) U rfl _ _ _ _ map slot) hy

#print axioms sealResult
#print axioms replayResult
end Aperture.Graded.Port.Numerical.ModelBuildConsume
