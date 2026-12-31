import ParameterFreeReaders.Fundamental

/-! Numeric histories and an extension-first Kleene--Brouwer comparison.
The generic argument works for any locally accessible transition system
with a uniquely determined child at each natural-number label. -/
namespace ParameterFreeReaders

inductive KB : List Nat → List Nat → Prop where
  | extendRoot {i xs} : KB (i::xs) []
  | smaller {i j xs ys} : i < j → KB (i::xs) (j::ys)
  | same {i xs ys} : KB xs ys → KB (i::xs) (i::ys)

namespace History

variable {Node : Type} (Next : Node → Nat → Node → Prop)

def Legal (c : Node) : List Nat → Prop
  | [] => True
  | i::xs => ∃ c', Next c i c' ∧ Legal c' xs

def Edge (c' c : Node) : Prop := ∃ i, Next c i c'

def Rel (root : Node) (x y : List Nat) : Prop :=
  Legal Next root x ∧ KB x y

variable {Next}

theorem prepend_acc {root child : Node} {i : Nat}
    (det : ∀ {c j d e}, Next c j d → Next c j e → d=e)
    (edge : Next root i child)
    (lower : ∀ j, j < i → ∀ xs, Legal Next root (j::xs) →
       Acc (Rel Next root) (j::xs))
    {xs : List Nat} (h : Acc (Rel Next child) xs) :
    Acc (Rel Next root) (i::xs) := by
  induction h with
  | intro xs hpred ih =>
    apply Acc.intro
    intro ys hy
    obtain ⟨hlegal,hkb⟩ := hy
    cases hkb with
    | smaller hlt => exact lower _ hlt _ hlegal
    | same hlt =>
      obtain ⟨child',he,htail⟩ := hlegal
      have eq := det edge he
      subst child'
      exact ih _ ⟨htail,hlt⟩

/-- Numeric KB well-foundedness for all valid finite histories from an
accessible root. The proof is induction on accessibility of the
actual root, then strong induction on the first label, then induction
on accessibility of the child's suffix history. -/
theorem kb_accessible {root : Node}
    (det : ∀ {c j d e}, Next c j d → Next c j e → d=e)
    (h : Acc (Edge Next) root) :
    ∀ xs, Legal Next root xs → Acc (Rel Next root) xs := by
  induction h with
  | intro c hchild ih =>
    have hhead : ∀ i xs, Legal Next c (i::xs) →
        Acc (Rel Next c) (i::xs) := by
      intro i
      induction i using Nat.strongRecOn with
      | ind i ihLabel =>
        intro xs hx
        obtain ⟨child,he,hxs⟩ := hx
        exact prepend_acc (Next := Next) det he ihLabel (ih child ⟨i,he⟩ xs hxs)
    intro xs hx
    cases xs with
    | nil =>
      apply Acc.intro
      intro ys hy
      obtain ⟨hvalid,hkb⟩ := hy
      cases hkb
      exact hhead _ _ hvalid
    | cons i xs =>
      exact hhead _ _ hx

/-- Restrict the comparison to legal paths. -/
theorem kb_wellFounded {root : Node}
    (det : ∀ {c j d e}, Next c j d → Next c j e → d=e)
    (h : Acc (Edge Next) root) :
    WellFounded (fun x y : {xs : List Nat // Legal Next root xs} =>
      KB x.val y.val) := by
  have lift (xs : List Nat) (hacc : Acc (Rel Next root) xs) :
      ∀ hvalid : Legal Next root xs,
        Acc (fun x y : {ys : List Nat // Legal Next root ys} => KB x.val y.val)
            (⟨xs,hvalid⟩ : {ys : List Nat // Legal Next root ys}) := by
    induction hacc with
    | intro xs hp ih =>
      intro hx
      apply Acc.intro
      intro y hy
      exact ih y.val ⟨y.property,hy⟩ y.property
  constructor
  intro x
  exact lift x.val (kb_accessible (Next := Next) det h x.val x.property) x.property

end History

/-- A labelled step records the actual natural-number choice of a
draw. Every other microstep has label zero. -/
def LabelStep (op : Op) (c : Config) (i : Nat) (d : Config) : Prop :=
  Step op d c ∧
   match c with
   | .eval .draw _ k => d = .ret (.num i) k
   | _ => i = 0

theorem labelStepDet {op c i d e}
    (h₁ : LabelStep op c i d) (h₂ : LabelStep op c i e) : d=e := by
  obtain ⟨h₁,hInd₁⟩ := h₁
  obtain ⟨h₂,hInd₂⟩ := h₂
  cases h₁ <;> cases h₂ <;> simp_all

theorem allStepsLabelled {op c d} (h : Step op d c) :
    ∃ i, LabelStep op c i d := by
  cases h with
  | draw => exact ⟨_, Step.draw, rfl⟩
  | _ => exact ⟨0, by constructor <;> first | rfl | (constructor <;> assumption) | assumption⟩

theorem edgeAcc {op c} (h : Acc (Step op) c) :
    Acc (History.Edge (LabelStep op)) c := by
  induction h with
  | intro c hstep ih =>
    apply Acc.intro
    intro d hd
    obtain ⟨i,hs⟩ := hd
    exact ih d hs.1

/-- Exact domain of valid labelled execution histories. -/
abbrev LegalHistory (op : Op) (t : Term) :=
  {xs : List Nat // History.Legal (LabelStep op) (.eval t [] .done) xs}

/-- Ambient well-foundedness of the extension-first numerical history
comparison for the paper's explicit admitted reader syntax. No
well-foundedness assumption on the input reader is present. -/
theorem closedReader_history_wf {t a} (h : Typed [] t a) (op : Op) :
    WellFounded (fun x y : LegalHistory op t => KB x.val y.val) :=
  History.kb_wellFounded labelStepDet (edgeAcc (closedReader_accessible h op))

#print axioms History.kb_wellFounded
#print axioms labelStepDet
#print axioms allStepsLabelled
#print axioms closedReader_history_wf

end ParameterFreeReaders
