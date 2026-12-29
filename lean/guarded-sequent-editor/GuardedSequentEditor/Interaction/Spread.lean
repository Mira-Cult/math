import GuardedSequentEditor.Draft.Context
import GuardedSequentEditor.Interaction.Play
set_option autoImplicit false
namespace StockLazyUnifiedSafe
open StockIndexedCutTree StockLazyUnifiedCommand StockLazyUnifiedPlay
universe u
variable {Code : Frame → Type u}
def children {k : Nat} {C : Frame} (a : Action Code k C) :
    List (Σ F, Cmd Code k F) :=
  match a with
  | .go c => [⟨C,c⟩]
  | .andF _ _ _ _ _ l r => [⟨_,l⟩,⟨_,r⟩]
  | .andT _ _ _ _ _ c => [⟨_,c⟩]
  | .notT _ _ _ c => [⟨_,c⟩]
  | .notF _ _ _ c => [⟨_,c⟩]
  | .allT _ _ _ _ _ _ c => [⟨_,c⟩]
  | .fresh _ _ _ _ _ _ c => [⟨_,c⟩]
  | .betaT _ _ _ _ _ c => [⟨_,c⟩]
  | .betaF _ _ _ _ _ c => [⟨_,c⟩]
  | _ => []


end StockLazyUnifiedSafe
namespace GuardedSequentEditor.Interaction
open StockIndexedCutTree StockLazyUnifiedCommand StockLazyUnifiedPlay StockSponsor.Live
open StockLazyUnifiedSafe (children)
variable {Code : Frame → Type} {k : Nat} {C : Frame}
def spread : Action Code k C → Draft k (Cmd Code k) C
  | .go x => .wrap .pass (.port x)
  | .andT a b l r h x => .wrap (.andT a b l r h) (.port x)
  | .andF a b l r h x y => .fork (.andF a b l r h) (.port x) (.port y)
  | .fresh s a n l h t x => .wrap (.fresh s a n l h t) (.port x)
  | .notT a l h x => .wrap (.notT a l h) (.port x)
  | .notF a l h x => .wrap (.notF a l h) (.port x)
  | .allT s a t l h ht x => .wrap (.allT s a t l h ht) (.port x)
  | .betaT s a t l h x => .wrap (.betaT s a t l h) (.port x)
  | .betaF s a t l h x => .wrap (.betaF s a t l h) (.port x)
  | .done t ht => .leaf (.done t ht)
  | .identity p n => .leaf (.identity p n)

theorem spread_children (a : Action Code k C) : (spread a).todo = children a := by cases a <;> rfl

theorem spread_used (a : Action Code k C) : (spread a).used [] := by cases a <;> trivial


#print axioms spread_children
#print axioms spread_used
end GuardedSequentEditor.Interaction
