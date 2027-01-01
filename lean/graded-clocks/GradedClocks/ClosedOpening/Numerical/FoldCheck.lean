import GradedClocks.ClosedOpening.Numerical.Fold
import GradedClocks.ClosedOpening.Numerical.Build

/-!
# Primitive recursive checks for local stored-fold inferences

Search terms · simple one-slot forms | blank tree | retained stencil |
colour-zero transport | reversed gap | physical guard payloads

Finite lookups at the external width recognize allowed bodies and return
the exact blank tree and its minimum required budget. The number, guard and
pair tests inspect the full row codes. In particular the pair checks the
stencil budget and the entire tree independently of the wire digit.
-/
set_option autoImplicit false
namespace Aperture.Graded.Port.Numerical.Fold
open Aperture.Bridge Aperture.KB Aperture.Batch Aperture.Graded.Raw
open Aperture.Code

private def simpleForms : Nat → List Form
  | 0 => [.out, .slot 0]
  | h+1 => [.out, .slot 0] ++
      (simpleForms h).flatMap fun x => (simpleForms h).map (Form.arr x)

private theorem simpleForms_iff (h : Nat) (a : Form) :
    a ∈ simpleForms h ↔ a.plain = true ∧ a.fits 1 = true ∧ a.heightCode ≤ h := by
  induction h generalizing a with
  | zero =>
    cases a <;> simp [simpleForms, Form.plain, Form.fits, Form.heightCode]
  | succ h ih =>
    cases a <;> simp [simpleForms, Form.plain, Form.fits, Form.heightCode, List.mem_flatMap,
      ih, Nat.max_le] <;> grind

private def blank (a : Form) := treeEncode a.blankTree + 1

private def lookupBody (f : Form → Nat) (d : Nat) : E :=
  FiniteDispatch.select formEncode (fun a => constant (f a)) (.proj 0) (simpleForms (max d 2))

private abbrev bodyTable := lookupBody blank
private abbrev heightTable := lookupBody (fun a => a.blankTree.height)

private theorem lookup_hit {d : Nat} {a : Form} (h : bodyOK d a) (f : Form → Nat) :
    unary (lookupBody f d) (formEncode a) = f a := by
  unfold unary lookupBody
  refine (FiniteDispatch.hit (key := formEncode) (fun e => formEncode_inj e) _ _ _ (t := a)
    rfl ((simpleForms_iff _ _).mpr h)).trans ?_
  exact runConstant _ _

private theorem table_hit {d : Nat} {a : Form} (h : bodyOK d a) :
    unary (bodyTable d) (formEncode a) = blank a := lookup_hit h _

private theorem table_miss {d i : Nat} (h : ¬ ∃ a, bodyOK d a ∧ formEncode a = i) :
    unary (bodyTable d) i = 0 := by
  unfold unary bodyTable lookupBody
  exact FiniteDispatch.miss _ _ _ _ fun a ha e =>
    h ⟨a, (simpleForms_iff _ _).mp ha, e.symm⟩

def bodyPR (d : Nat) : PR 1 := chooseZero (bodyTable d) (constant 0) (constant 1)

theorem bodyPR_all (d i : Nat) :
    unary (bodyPR d) i = 1 ↔ ∃ a, bodyOK d a ∧ formEncode a = i := by
  rw [bodyPR, zeroEq, constEq, constEq]
  constructor
  · intro e
    apply Classical.byContradiction
    intro h
    simp [table_miss h] at e
  · rintro ⟨a,ha,rfl⟩
    simp [table_hit ha, blank]

theorem bodyPR_exact (d : Nat) (a : Form) :
    unary (bodyPR d) (formEncode a) = 1 ↔ bodyOK d a := by
  rw [bodyPR_all]
  exact ⟨fun ⟨_,h,e⟩ => formEncode_inj e ▸ h, fun h => ⟨a,h,rfl⟩⟩

private def formField (p : E) := left (right p)
private def valueField (p : E) := right (right p)
private def check (a b : E) := eqIf a b (constant 1) (constant 0)
private def both (a b : E) := eqIf a (constant 1) b (constant 0)
private def binary (f : E) : PR 2 := one f (pair (.proj 0) (.proj 1))

private theorem check_iff (a b : E) (s : Nat) :
    unary (check a b) s = 1 ↔ unary a s = unary b s := by
  simp [check, ifEq, constEq]

private theorem both_iff (a b : E) (s : Nat) :
    unary (both a b) s = 1 ↔ unary a s = 1 ∧ unary b s = 1 := by
  simp only [both, ifEq, constEq]
  split <;> simp_all

private theorem binary_eq (f : E) (a b : Nat) :
    test (binary f) a b = unary f (encode a b) := by
  unfold binary test
  rw [runOne, runPair]
  rfl

private theorem sameForm (a b : Form) : formEncode a = formEncode b ↔ a = b :=
  ⟨formEncode_inj, congrArg formEncode⟩

private theorem sameValue (x y : Cell) :
    Graded.Code.box (payload.box x) = Graded.Code.box (payload.box y) ↔ x = y :=
  ⟨boxCode_inj, congrArg (Graded.Code.box ∘ payload.box)⟩

/-- The input age and numerical payload are unrestricted. -/
def numberPR : PR 1 :=
  let p : E := .proj 0
  let box := valueField p
  both (check (Graded.Code.tag box) (constant 7))
    (both (check (right (Graded.Code.args box)) (constant 1))
      (check (formField p) (constant (formEncode numberBody))))

theorem numberPR_exact (p : Row) : unary numberPR p.code = 1 ↔ number p := by
  obtain ⟨r,a,v⟩ := p
  cases v <;> simp (config := {decide := true}) only
    [numberPR, number, both_iff, check_iff, Graded.Code.tag, Graded.Code.args,
      formField, valueField, Row.code, Relabel.box, Graded.Code.box, Graded.Code.frame,
      clock_code, sameForm, true_and, false_and]
  rename_i _ b
  cases b <;> simp [Aperture.Code.bit]

/-- The same body and captured value are required on both sides.
Height is not a licensing condition on a guard. -/
private def carried (p c data : E) :=
  both (check (formField c) (formField p))
    (check (valueField c) (right (right (right data))))

private def shiftOK (p c link dir : E) :=
  check (Graded.Code.getCode dir (constant 0) link (left c)) (inc (left p))

private theorem shiftOK_iff {p c link dir : E} {x : Nat} {m : Link} {b : Bool}
    (hl : unary link x = Graded.Code.link m) (hb : unary dir x = Aperture.Code.bit b) :
    unary (shiftOK p c link dir) x = 1 ↔
      m.get b 0 (unary (left c) x) = some (unary (left p) x) := by
  rw [shiftOK, check_iff, Graded.Code.getExact hb (constEq 0 _) hl (i := left c) rfl, incEq]
  cases m.get b 0 (unary (left c) x) <;> simp [opt]

def guardPR : PR 2 :=
  let p := left (.proj 0)
  let c := right (.proj 0)
  let x := valueField p
  let data := Graded.Code.args x
  binary (both (check (Graded.Code.tag x) (constant 9))
    (both (carried p c data) (shiftOK p c (left (right data)) (left (right (right data))))))

theorem guardPR_exact (p c : Row) : test guardPR p.code c.code = 1 ↔ guard p c := by
  obtain ⟨r,a,v⟩ := p
  cases v <;> simp (config := {decide := true}) only
    [guardPR, guard, binary_eq, both_iff, carried, check_iff, Graded.Code.tag, Graded.Code.args,
      formField, valueField, Row.code, Relabel.box, Graded.Code.box, Graded.Code.frame,
      clock_code, sameForm, sameValue, true_and, false_and]
  rename_i h m b v
  rw [shiftOK_iff (m := m) (b := b) (by simp only [clock_code])
    (by simp only [clock_code])]
  simp only [clock_code, and_assoc]

private def stencilOK (d : Nat) (body w : E) :=
  both (check (one (bodyTable d) body) (inc (right w)))
    (ltIf (left w) (one (heightTable d) body) (constant 0)
      (ltIf (constant d) (left w) (constant 0) (constant 1)))

private theorem stencilRaw {d i : Nat} {body w : E} {a : Form} {h t : Nat}
    (hb : unary body i = formEncode a) (hw : unary w i = encode h t) :
    unary (stencilOK d body w) i = 1 ↔
      bodyOK d a ∧ t = treeEncode a.blankTree ∧ a.blankTree.height ≤ h ∧ h ≤ d := by
  have run (f : E) : unary (one f body) i = unary f (unary body i) := runOne _ _ _
  rw [stencilOK, both_iff, check_iff, run, hb]
  simp only [clock_code, hw, run, hb]
  by_cases ok : bodyOK d a
  · have ht : unary (heightTable d) (formEncode a) = a.blankTree.height := lookup_hit ok _
    simp [table_hit ok,blank,ht,ok,eq_comm]
    intro _
    split <;> try split
    all_goals omega
  · have miss : ¬ ∃ b, bodyOK d b ∧ formEncode b = formEncode a :=
      fun ⟨_,b,e⟩ => ok (formEncode_inj e ▸ b)
    simp [table_miss miss,ok]

private theorem stencilOK_iff {d i : Nat} {body w : E} {a : Form} {u : Stencil 0}
    (hb : unary body i = formEncode a) (hw : unary w i = stencilEncode u) :
    unary (stencilOK d body w) i = 1 ↔ bodyOK d a ∧ u.u = a.blankTree ∧ u.h ≤ d := by
  rw [stencilRaw hb (show unary w i = encode u.h (treeEncode u.u) from hw)]
  constructor
  · rintro ⟨ok,e,_,h⟩
    exact ⟨ok,treeEncode_inj e,h⟩
  · rintro ⟨ok,e,h⟩
    exact ⟨ok,congrArg treeEncode e,e ▸ u.fits,h⟩

/-- The pair rule carries ages along the blank link in the direction
opposite to the stored bit. The retained budget may exceed the height. -/
def pairPR (d : Nat) : PR 2 :=
  let p := left (.proj 0)
  let c := right (.proj 0)
  let x := valueField p
  let data := Graded.Code.args x
  let link := Graded.Code.gapCode (left (right data))
  let dir := neg (left (right (right data)))
  binary (both (check (Graded.Code.tag x) (constant 6))
    (both (carried p c data)
      (both (shiftOK p c link dir) (stencilOK d (formField p) (left data)))))

theorem pairPR_exact (d : Nat) (p c : Row) :
    test (pairPR d) p.code c.code = 1 ↔ bodyOK d p.body ∧ paired d p c := by
  obtain ⟨r,a,v⟩ := p
  cases v <;> simp (config := {decide := true}) only
    [pairPR, paired, binary_eq, both_iff, carried, check_iff, Graded.Code.tag, Graded.Code.args,
      formField, valueField, Row.code, Relabel.box, Graded.Code.box, Graded.Code.frame,
      clock_code, sameForm, sameValue, true_and, false_and, and_false]
  rename_i w j b v
  rw [shiftOK_iff (m := Graded.gap j) (b := !b)
    (by rw [Graded.Code.gapExact]; simp only [clock_code])
    (by cases b <;> simp [clock_code, Aperture.Code.bit]),
    stencilOK_iff (a := a) (u := w) (by simp only [clock_code]) (by simp only [clock_code]; rfl)]
  simp only [clock_code]
  grind

/-- Equality of the two extra fields recovers a genuine row from any
natural number. This requires no decoder for arbitrary box codes. -/
private theorem recover (i : Nat) (a : Form) (v : Cell)
    (e : (decode (decode i).2).1 = formEncode a ∧
         (decode (decode i).2).2 = Graded.Code.box (payload.box v)) :
    ∃ c : Row, c.code = i := by
  refine ⟨⟨(decode i).1, a, v⟩, ?_⟩
  simp only [Row.code, ← e.1, ← e.2, encoded]

/-- An earlier row need not itself be assumed to encode a typed value.
If the parent is typed, matching both carried fields forces its type. -/
theorem guardPR_raw (p : Row) (i : Nat) (ok : test guardPR p.code i = 1) :
    ∃ c : Row, c.code = i ∧ guard p c := by
  have row : ∃ c : Row, c.code = i := by
    obtain ⟨r,a,v⟩ := p
    cases v <;> simp (config := {decide := true}) only
      [guardPR, binary_eq, both_iff, carried, check_iff, Graded.Code.tag, Graded.Code.args,
       formField, valueField, Row.code, Relabel.box, Graded.Code.box, Graded.Code.frame,
       clock_code, true_and, false_and] at ok
    exact recover i a _ ok.1
  obtain ⟨c,rfl⟩ := row
  exact ⟨c,rfl,(guardPR_exact p c).mp ok⟩

theorem pairPR_raw (d : Nat) (p : Row) (i : Nat) (ok : test (pairPR d) p.code i = 1) :
    ∃ c : Row, c.code = i ∧ paired d p c := by
  have row : ∃ c : Row, c.code = i := by
    obtain ⟨r,a,v⟩ := p
    cases v <;> simp (config := {decide := true}) only
      [pairPR, binary_eq, both_iff, carried, check_iff, Graded.Code.tag, Graded.Code.args,
       formField, valueField, Row.code, Relabel.box, Graded.Code.box, Graded.Code.frame,
       clock_code, true_and, false_and] at ok
    exact recover i a _ ok.1
  obtain ⟨c,rfl⟩ := row
  exact ⟨c,rfl,((pairPR_exact d p c).mp ok).2⟩

private theorem check_bit (a b : E) (s : Nat) :
    unary (check a b) s = 0 ∨ unary (check a b) s = 1 := by
  simp only [check, ifEq, constEq]
  split <;> simp

private theorem both_bit (a b : E) (s : Nat) (h : unary b s = 0 ∨ unary b s = 1) :
    unary (both a b) s = 0 ∨ unary (both a b) s = 1 := by
  rw [both, ifEq, constEq, constEq]
  split
  · exact h
  · exact .inl rfl

theorem bodyPR_bit (d x : Nat) : unary (bodyPR d) x = 0 ∨ unary (bodyPR d) x = 1 := by
  simp only [bodyPR, zeroEq, constEq]
  split <;> simp

theorem numberPR_bit (p : Nat) : unary numberPR p = 0 ∨ unary numberPR p = 1 :=
  both_bit _ _ _ (both_bit _ _ _ (check_bit _ _ _))

theorem guardPR_bit (p c : Nat) : test guardPR p c = 0 ∨ test guardPR p c = 1 := by
  rw [guardPR, binary_eq]
  exact both_bit _ _ _ (both_bit _ _ _ (check_bit _ _ _))

theorem pairPR_bit (d p c : Nat) :
    test (pairPR d) p c = 0 ∨ test (pairPR d) p c = 1 := by
  rw [pairPR, binary_eq]
  apply both_bit
  apply both_bit
  apply both_bit
  apply both_bit
  simp only [ltEq, constEq]
  split
  · exact .inl rfl
  · split <;> simp

/-- The lower bound must be tested on numerical roots, where no
proof of Stencil.fits is available. This holds for any cache or child. -/
theorem pairPR_budget (d r h t j b v cache c : Nat) (a : Form)
    (ok : test (pairPR d) (encode r (encode (formEncode a)
      (Graded.Code.frame 6 (encode (encode h t) (encode j (encode b v))) cache))) c = 1) :
    t = treeEncode a.blankTree ∧ a.blankTree.height ≤ h ∧ h ≤ d := by
  rw [pairPR,binary_eq,both_iff,both_iff,both_iff] at ok
  exact ((stencilRaw (a := a) (h := h) (t := t)
    (by simp only [formField,clock_code]) (by simp only [valueField,Graded.Code.args,
      Graded.Code.frame,clock_code])).mp ok.2.2.2).2

/-- The number body has height two. A forged zero budget used to
pass on the genuine child at age one, independently of the width. -/
theorem pairPR_short (d a : Nat) :
    test (pairPR d) (encode 0 (encode (formEncode numberBody)
      (Graded.Code.frame 6 (encode (encode 0 (treeEncode numberBody.blankTree))
        (encode 0 (encode 0 (Graded.Code.box (.num a true))))))))
      (Row.code ⟨1,numberBody,.num a true⟩) = 0 := by
  apply (pairPR_bit ..).resolve_right
  intro ok
  exact (by decide : ¬ numberBody.blankTree.height ≤ 0) (pairPR_budget _ _ _ _ _ _ _ _ _ _ ok).2.1

/-- A zero-height guard still transports a valid number. The numerical
age and the number inside the box are independent, unbounded inputs. -/
theorem zero_guard (a r : Nat) :
    let p : Row := ⟨r+1, numberBody, .guard 0 (.shift 1) false (.num a true)⟩
    let c : Row := ⟨r, numberBody, .num a true⟩
    unary numberPR c.code = 1 ∧ test guardPR p.code c.code = 1 := by
  dsimp only
  rw [numberPR_exact, guardPR_exact]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Even on a genuine number child, the same budget and same canonical
wire digit are insufficient. A hidden hit invalidates the certificate. -/
theorem pair_requires_blank_tree (a : Nat) :
    let c : Row := ⟨1, numberBody, .num a true⟩
    let p := fun w => Row.mk 0 numberBody (.pair w 0 false c.value)
    ∃ u v : Stencil 0, u.h = v.h ∧ Raw.wireCode u = Raw.wireCode v ∧
      unary numberPR c.code = 1 ∧ test (pairPR 2) (p u).code c.code = 1 ∧
      test (pairPR 2) (p v).code c.code = 0 := by
  let u : Stencil 0 := ⟨2, numberBody.blankTree, by decide⟩
  let v : Stencil 0 := ⟨2, .arr (.arr .blank (.hit 0)) (.arr .blank .blank), by decide⟩
  dsimp only
  refine ⟨u,v,rfl,rfl,(numberPR_exact _).mpr rfl, (pairPR_exact ..).mpr ?_, ?_⟩
  · exact ⟨⟨rfl, rfl, Nat.le_refl 2⟩, rfl, rfl, rfl, rfl, Nat.le_refl 2⟩
  · exact (pairPR_bit ..).resolve_right fun h => by
      have e := ((pairPR_exact ..).mp h).2.2.2.2.1
      cases e

end Aperture.Graded.Port.Numerical.Fold

namespace Aperture.Graded.Port.Numerical.Fold
open Aperture.Code Aperture.Bridge

/-- These are the literal finite lookups used by pairPR. -/
def blankLookupCode (d : Nat) : E := bodyTable d
def heightLookupCode (d : Nat) : E := heightTable d

theorem blankLookupCode_exact {d : Nat} {a : Form} (h : bodyOK d a) :
    unary (blankLookupCode d) (formEncode a) = treeEncode a.blankTree + 1 :=
  table_hit h

theorem heightLookupCode_exact {d : Nat} {a : Form} (h : bodyOK d a) :
    unary (heightLookupCode d) (formEncode a) = a.blankTree.height :=
  lookup_hit h _

end Aperture.Graded.Port.Numerical.Fold
