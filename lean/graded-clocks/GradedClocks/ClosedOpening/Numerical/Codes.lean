import GradedClocks.ClosedOpening.Numerical.Interface
import ArithmeticCoding.PRCode

/-!
# Faithful payloads and exact launch

Search terms · fixed-width prefix parser | injective plan and stencil codes |
unbounded launch fuel | complete captured pool

The external digit parser needs a bound on height and slots. The separate
storage code retains all fields even when the plan exceeds those bounds.
-/
set_option autoImplicit false

namespace Aperture.Graded.Port.Numerical
open Aperture.Bridge Aperture.KB Aperture.Batch Aperture.Code
open Aperture.Graded.Raw
open Aperture.PRA.Object (encodeInj)

/-- Decoding distinguishes both prefix and unconsumed suffix. -/
theorem put_inj {d k n m x y : Nat} {a b : Form}
    (ha : a.fits n) (na : n ≤ d+1) (sa : a.heightCode < k)
    (hb : b.fits m) (mb : m ≤ d+1) (sb : b.heightCode < k)
    (h : Form.put d a x = Form.put d b y) : a = b ∧ x = y := by
  have e := congrArg (Form.get d k) h
  rwa [Form.unpack a ha na sa, Form.unpack b hb mb sb, Prod.mk.injEq] at e

theorem formEncode_inj {a b : Form} (h : formEncode a = formEncode b) : a = b := by
  induction a generalizing b <;> cases b <;> simp [formEncode, encodeInj] at h <;> grind

theorem entryEncode_inj {a b : Entry} (h : entryEncode a = entryEncode b) : a = b := by
  cases a <;> cases b <;> simp [entryEncode] at h <;> try rfl
  exact congrArg Entry.val (formEncode_inj h)

theorem planEncode_inj {q t : Plan} (h : planEncode q = planEncode t) : q = t := by
  obtain ⟨f, z, a, xs, b⟩ := q
  obtain ⟨g, u, c, ys, r⟩ := t
  simp only [planEncode, encodeInj] at h
  obtain ⟨rfl, rfl, e, l, hbit⟩ := h
  obtain rfl := formEncode_inj e
  have m := congrArg unpack l
  simp only [unpack_pack, List.map_inj_right (fun _ _ => entryEncode_inj)] at m
  subst ys
  cases b <;> cases r <;> first | rfl | contradiction

theorem treeEncode_inj {u v : Wire 0} (h : treeEncode u = treeEncode v) : u = v := by
  induction u generalizing v <;> cases v <;> simp only [treeEncode, encodeInj] at h <;> grind [Fin.ext]

theorem stencilEncode_inj {u v : Stencil 0} (h : stencilEncode u = stencilEncode v) : u = v := by
  obtain ⟨h₁, a, ha⟩ := u
  obtain ⟨h₂, b, hb⟩ := v
  obtain ⟨rfl, e⟩ := encodeInj.mp h
  obtain rfl := treeEncode_inj e
  rfl

/-- A numerical Build result determines the whole optional action,
including both outputs of Feed and the stencil of Seal. -/
theorem buildAnswer_inj {x y : Option Move} (h : buildAnswer x = buildAnswer y) : x = y := by
  cases x with
  | none => cases y <;> simp [buildAnswer] at h ⊢
  | some x =>
    cases y with
    | none => simp [buildAnswer] at h
    | some y =>
      cases x <;> cases y <;> simp [buildAnswer, moveCode, encodeInj] at h ⊢
      · exact h
      · exact planEncode_inj h
      · exact ⟨planEncode_inj h.1, planEncode_inj h.2⟩
      · exact ⟨planEncode_inj h.1, stencilEncode_inj h.2⟩
      · exact planEncode_inj h

theorem decisionCode_inj {u v : Decision (Stencil 0)}
    (h : decisionCode u = decisionCode v) : u = v := by
  cases u <;> cases v <;> simp [decisionCode, encodeInj] at h ⊢
  · exact h
  · exact ⟨stencilEncode_inj h.1, stencilEncode_inj h.2⟩
  · exact stencilEncode_inj h

/-- Launch pairs the unrestricted input with the fixed initial environment. -/
def launchPlanPR : PR 1 :=
  pair (.proj 0) (constant (encode 0 (encode (formEncode .out)
    (encode (pack [entryEncode .port]) (Aperture.Code.bit false)))))

theorem launchPlanPR_exact : LaunchExact launchPlanPR := by
  intro a
  rw [launchPlanPR, pairEq, varEq, constEq]
  rfl

/-- The fuel projection recovers even an input beyond every fixed roster. -/
theorem launchPlanPR_fuel (a : Nat) : (decode (unary launchPlanPR a)).1 = a := by
  rw [launchPlanPR_exact a, planEncode, decoded]
  rfl

/-- The same budget and canonical decision digit can conceal different
sub-stencils. The full payload distinguishes these two trees
of the raw decision grammar. -/
theorem stencilDigitCollision :
    ∃ u v : Stencil 0, u.h = v.h ∧ Raw.wireCode u = Raw.wireCode v ∧
      stencilEncode u ≠ stencilEncode v := by
  let u : Stencil 0 := ⟨1, .pair .blank, by decide⟩
  let v : Stencil 0 := ⟨1, .pair (.hit 0), by decide⟩
  refine ⟨u, v, rfl, rfl, ?_⟩
  intro h
  have e := congrArg Stencil.u (stencilEncode_inj h)
  cases e

end Aperture.Graded.Port.Numerical
