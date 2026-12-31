import OrderGradedTyping

/-! Auxiliary traversal for an independently pure order expression.
Reply zero is reserved for a terminal constructor-tag probe. A positive
reply triggers an ordinary child computation; a second reply chooses a
binary or indexed child. The order is not defined using this traversal. -/
set_option autoImplicit false
namespace NativeLongAsk.OrderTraversal
open OrderPotential OrderFormation OrderGradedTyping

def R : Ty := .arr CN CN

theorem rGraded (g : Nat) (Δ : List Kind) : Graded g Δ R .star := .arr (cnGraded g Δ) (cnGraded g Δ)

theorem numeralG (g : Nat) (Δ : List Kind) (Γ : List Ty) (n : Nat) :
    GTyped g Δ Γ (numeral n) CN := by
  let Δ' := Kind.star::Δ
  let A := Ty.var 0
  let C := A :: Ty.arr A A :: Γ.map (fun a=>a.ren (·+1))
  have a : Graded g Δ' A .star := .var rfl (allowedStar _)
  have body : ∀ n, GTyped g Δ' C (iterateBody n) A := by
    intro n; induction n with
    | zero => exact .var rfl a
    | succ n ih => exact .app (.var rfl (.arr a a)) ih
  exact .gen (allowedStar _) (.lam (.arr a a) (.lam a (body n)))

/-- The choice is performed on unevaluated thunks. Church iteration
returns the first thunk at zero and the second at every positive reply. -/
def select (n a b : Term) : Term :=
  .app (.app (.spec n R) (.lam R (b.ren (·+1)))) a

theorem selectG {g : Nat} {Δ : List Kind} {Γ : List Ty} {n a b : Term}
    (hn : GTyped g Δ Γ n CN) (ha : GTyped g Δ Γ a R) (hb : GTyped g Δ Γ b R) :
    GTyped g Δ Γ (select n a b) R := by
  have spec := GTyped.spec hn (rGraded g Δ)
  have spec' : GTyped g Δ Γ (.spec n R) (.arr (.arr R R) (.arr R R)) := spec
  have constant := GTyped.lam (rGraded g Δ) (hb.ren (Γ':=R::Γ) (·+1) (fun _ _ e=>e))
  exact .app (.app spec' constant) ha

def leaf (tag : Nat) : Term := .lam CN (numeral tag)

theorem leafG (g : Nat) (Δ : List Kind) (Γ : List Ty) (tag : Nat) : GTyped g Δ Γ (leaf tag) R :=
  .lam (cnGraded _ _) (numeralG _ _ _ _)

/-- `child` is a value thunk or ordinary computation producing one; in
our use the argument is a thunk value. Probe mode never enters it. -/
def probe (tag : Nat) (child : Term) : Term :=
  .lam CN (.ask (.lam CN (.app (select (.var 0) (leaf tag) (child.ren (·+2))) (numeral 0))))

theorem probeG {g : Nat} {Δ : List Kind} {Γ : List Ty} {child : Term}
    (tag : Nat) (h : GTyped g Δ Γ child R) : GTyped g Δ Γ (probe tag child) R := by
  exact .lam (cnGraded _ _) (.ask (.lam (cnGraded _ _) (.app
    (selectG (.var rfl (cnGraded _ _)) (leafG _ _ _ _)
      (h.ren (Γ':=CN::CN::Γ) (·+2) (fun _ _ e=>e))) (numeralG _ _ _ _))))

def binaryChild : Term := .lam CN (.ask (.lam CN
  (.app (select (.var 0) (.var 3) (.var 2)) (numeral 0))))

theorem binaryChildG (g : Nat) (Δ : List Kind) : GTyped g Δ [R,R] binaryChild R :=
  .lam (cnGraded _ _) (.ask (.lam (cnGraded _ _) (.app
    (selectG (.var rfl (cnGraded _ _)) (.var rfl (rGraded _ _)) (.var rfl (rGraded _ _)))
    (numeralG _ _ _ _))))

def binary (tag : Nat) : Term := .lam R (.lam R (probe tag binaryChild))

theorem binaryG (g : Nat) (Δ : List Kind) (tag : Nat) :
    GTyped g Δ [] (binary tag) (.arr R (.arr R R)) :=
  .lam (rGraded _ _) (.lam (rGraded _ _) (probeG tag (binaryChildG g Δ)))

def power : Term := .lam R (probe 4 (.var 0))

theorem powerG (g : Nat) (Δ : List Kind) : GTyped g Δ [] power (.arr R R) :=
  .lam (rGraded _ _) (probeG 4 (.var rfl (rGraded _ _)))

def indexedChild : Term := .lam CN (.ask (.lam CN (.app (.app (.var 2) (.var 0)) (numeral 0))))

theorem indexedChildG (g : Nat) (Δ : List Kind) : GTyped g Δ [.arr CN R] indexedChild R :=
  .lam (cnGraded _ _) (.ask (.lam (cnGraded _ _) (.app
    (.app (.var rfl (.arr (cnGraded _ _) (rGraded _ _))) (.var rfl (cnGraded _ _)))
    (numeralG _ _ _ _))))

def indexed : Term := .lam (.arr CN R) (probe 5 indexedChild)

theorem indexedG (g : Nat) (Δ : List Kind) : GTyped g Δ [] indexed (.arr (.arr CN R) R) :=
  .lam (.arr (cnGraded _ _) (rGraded _ _)) (probeG 5 (indexedChildG _ _))

def I : Ty := .var 0

def sourceType : List Ty := [I,I,.arr I (.arr I I),.arr I (.arr I I),.arr I I,.arr (.arr CN I) I]

def primitiveType : List Ty := [R,R,.arr R (.arr R R),.arr R (.arr R R),.arr R R,.arr (.arr CN R) R]

def primitive : Nat → Term
  | 0 => leaf 0
  | 1 => leaf 1
  | 2 => binary 2
  | 3 => binary 3
  | 4 => power
  | 5 => indexed
  | _ => leaf 0

theorem primitiveG (g : Nat) (Δ : List Kind) (i : Nat) (A : Ty)
    (h : primitiveType[i]?=some A) : GTyped g Δ [] (primitive i) A := by
  rcases i with _|i
  · simp [primitiveType] at h; subst A; exact leafG _ _ _ _
  rcases i with _|i
  · simp [primitiveType] at h; subst A; exact leafG _ _ _ _
  rcases i with _|i
  · simp [primitiveType] at h; subst A; exact binaryG _ _ _
  rcases i with _|i
  · simp [primitiveType] at h; subst A; exact binaryG _ _ _
  rcases i with _|i
  · simp [primitiveType] at h; subst A; exact powerG _ _
  rcases i with _|i
  · simp [primitiveType] at h; subst A; exact indexedG _ _
  · simp [primitiveType] at h

def closeOrder (t : Term) : Term := (t.tySub (fun _=>R)).sub primitive

def traversal (t : Term) : Term := .app (closeOrder t) (numeral 0)

theorem closeOrderG {g : Nat} {t : Term} (h : GTyped g [.star] sourceType t I) :
    GTyped g [] [] (closeOrder t) R := by
  have h' := h.tySub (Γk:=[]) (fun _=>R) (by
    intro i k hi
    cases i with
    | zero => change some .star=some k at hi; cases hi; exact rGraded _ _
    | succ i => simp at hi)
  change GTyped g [] primitiveType _ R at h'
  exact h'.sub primitive (primitiveG g [])

theorem traversalG {g : Nat} {t : Term} (h : GTyped g [.star] sourceType t I) :
    GTyped g [] [] (traversal t) CN := .app (closeOrderG h) (numeralG _ _ _ _)

#print axioms closeOrderG
#print axioms traversalG
end NativeLongAsk.OrderTraversal
