import SourceProofTransport.Source.StockNatPlanFold

/-! All remaining unary signed matrix-plan wrappers, including genuine
Fresh and positive forall witnesses. Holed work moves by exact scopes. -/
namespace StockNatPlanUnary
open Z3Source RichGentzen RichGentzen.Signed StockNatMatrixCov StockNatPlanFold
open StockLocalNumberCheck

inductive Wrap where
  | notT (a : E)
  | notF (a : E)
  | andT (a b : E)
  | allT (s : Nat) (a w : E)
  | fresh (s : Nat) (a : E) (n : Nat)

def scope (w : Wrap) (C : Br) : Br :=
  match w with
  | .notT a => neg a::C
  | .notF a => pos a::C
  | .andT a b => pos a::pos b::C
  | .allT _ a t => pos (E.plug t 0 a)::C
  | .fresh s a n => neg (E.plug (.p s n) 0 a)::C

def encode (w : Wrap) (t : Tree) : Tree :=
  match w with
  | .notT a => .notT a t
  | .notF a => .notF a t
  | .andT a b => .andT a b t
  | .allT s a x => .allT s a x t
  | .fresh s a n => .fresh s a n t

def checkHead (k : Nat) (C : Br) : Wrap → Prop
  | .notT a => pos (.neg a) ∈ C
  | .notF a => neg (.neg a) ∈ C
  | .andT a b => pos (.conj a b) ∈ C
  | .allT s a x => pos (.all s a) ∈ C ∧ OK k [] x (.obj s)
  | .fresh s a n => neg (.all s a) ∈ C ∧ bound C ≤ n

theorem checked {k : Nat} {C : Br} {w : Wrap} {p : Tree} (h : checkHead k C w)
    (inner : p.check k (scope w C) = true) : (encode w p).check k C = true := by
  cases w with
  | notT a => simp only [scope,checkHead] at *; simp [encode,Tree.check,h,inner]
  | notF a => simp only [scope,checkHead] at *; simp [encode,Tree.check,h,inner]
  | andT a b => exact andTChecked h inner
  | allT s a t => simp only [scope,checkHead] at *; obtain ⟨here,ty⟩ := h; simp [encode,Tree.check,here,ty.check,inner]
  | fresh s a n => simp only [scope,checkHead] at *; obtain ⟨here,fresh⟩ := h; simp [encode,Tree.check,here,fresh,inner]

theorem prefixEdge (k : Nat) (C : Br) (w : Wrap) (p : Tree) (e : Install) :
    edge k C (encode w p) (addPath 0 e) = (edge k (scope w C) p e).map (encode w) := by
  rcases e with ⟨j,out⟩
  let moved : Hole := {j with path := 0::j.path}
  have link : plugAt k moved out (scope w C) p j.path = plugAt k j out (scope w C) p j.path :=
    plugNeed (h := moved) (j := j) rfl _
  change plugAt k moved out C (encode w p) (0::j.path) =
    (plugAt k j out (scope w C) p j.path).map (encode w)
  cases w <;> simp only [scope] at link <;> simp only [encode,plugAt,scope] <;> rw [link] <;> rfl

theorem prefixFold (k : Nat) (C : Br) (w : Wrap) (p : Tree) (es : List Install) :
    edits k C (encode w p) (es.map (addPath 0)) =
      (edits k (scope w C) p es).map (encode w) :=
  liftFold (edge k (scope w C)) (edge k C) (encode w) (addPath 0) (prefixEdge k C w) es

theorem exactScopeAndAudit {k : Nat} {C : Br} {w : Wrap} {p t : Tree} {es : List Install}
    (outerWell : well k C = true) (head : checkHead k C w)
    (tail : edits k (scope w C) p es = some t)
    (inner : t.check k (scope w C) = true) :
    edits k C (encode w p) (es.map (addPath 0)) = some (encode w t) ∧
      (encode w t).audit k C = true := by
  exact ⟨by rw [prefixFold,tail]; rfl,Bool.and_eq_true_iff.mpr ⟨outerWell,checked head inner⟩⟩

end StockNatPlanUnary
