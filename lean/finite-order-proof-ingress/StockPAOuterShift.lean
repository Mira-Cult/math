import StockScopeFieldShift
import SourceProofTransport.Source.StockPALeavesSymbolicSix

/-! Rigid translation of names in the actual PA outer Nat scope.
The command does not produce a fresh allowance from the old bracket;
only the existing signed literal's name payload is rehosted. -/
namespace StockPAOuterShift
open Z3Source RichGentzen RichGentzen.Signed StockScopeFieldShift
open StockPALeavesSymbolicThree (natOuter impF rightF)
open StockQuoteSyntaxSizes (units)
open StockReceiptFieldBound (highest)

def line (n : Nat) : Line → Line
  | .hyp a b => .hyp (shift n a) (shift n b)
  | .refl a => .refl (shift n a)
  | .sym e => .sym (line n e)
  | .trans e f => .trans (line n e) (line n f)
  | .succ e => .succ (line n e)
  | .add e f => .add (line n e) (line n f)
  | .mul e f => .mul (line n e) (line n f)
  | .inj a b e => .inj (shift n a) (shift n b) (line n e)
  | .addZ a => .addZ (shift n a)
  | .addS a b => .addS (shift n a) (shift n b)
  | .mulZ a => .mulZ (shift n a)
  | .mulS a b => .mulS (shift n a) (shift n b)

def tree (n : Nat) : Tree → Tree
  | .bot => .bot
  | .clash a b => .clash (shift n a) (shift n b)
  | .clashE d => .clashE (line n d)
  | .impossible a d => .impossible (shift n a) (line n d)
  | .notT a p => .notT (shift n a) (tree n p)
  | .notF a p => .notF (shift n a) (tree n p)
  | .andT a b p => .andT (shift n a) (shift n b) (tree n p)
  | .andF a b p q => .andF (shift n a) (shift n b) (tree n p) (tree n q)
  | .allT s a b p => .allT s (shift n a) (shift n b) (tree n p)
  | .fresh s a j p => .fresh s (shift n a) (n+j) (tree n p)
  | .betaT s a b p => .betaT s (shift n a) (shift n b) (tree n p)
  | .betaF s a b p => .betaF s (shift n a) (shift n b) (tree n p)

theorem rightFrame {n : Nat} {C D : Br} (h : Aligned n C D) (a b : E) :
    Aligned n (rightF (shift n a) (shift n b) C) (rightF a b D) := by
  unfold rightF
  have p := alignPos h (E.conj a (.neg b))
  have q := alignPos p (.neg b)
  have r := alignPos q a
  exact alignNeg r b

theorem numberShift (n : Nat) (a : E) : shift n (.number a) = .number (shift n a) := by
  simp only [E.number,E.invariant,E.induct,E.arr,E.iff,E.up2,shift,up]

theorem outerNat {n : Nat} {C D : Br} (h : Aligned n C D) (raw : E)
    {f g : E → Br → Tree}
    (body : ∀ x {C' D' : Br}, Aligned n C' D' →
      f (shift n x) C' = tree n (g x D')) :
    natOuter C (shift n raw) f = tree n (natOuter D raw g) := by
  let x := E.p 0 (bound D)
  let a := E.plug x 0 raw
  let b := E.number x
  have same : E.p 0 (bound C) = shift n x := freshMatch h 0
  have label : bound C = n+bound D := h
  have e : E.plug (shift n x) 0 (shift n raw) = shift n a := (plug n raw x 0).symm
  have b' : E.number (shift n x) = shift n b := (numberShift n x).symm
  have front := alignNeg h (E.arr b a)
  have hh := rightFrame front b a
  have next := body x hh
  unfold natOuter
  dsimp only
  rw [show E.p 0 (bound C) = shift n x from same,e,b',label]
  change _ = tree n (.fresh 0 (E.arr (.number (.slot 0)) raw) (bound D)
    (impF b a (g x (rightF b a (neg (E.arr b a)::D)))))
  simp only [impF,tree,shift]
  exact congrArg (Tree.fresh 0 (E.arr (.number (.slot 0)) (shift n raw)) (n+bound D))
    (congrArg (impF (shift n b) (shift n a)) next)

theorem actualOuterNat {n : Nat} {C D : Br} (h : Aligned n C D) (raw : E)
    {f g : E → Br → Tree}
    (body : ∀ {C' D' : Br}, Aligned n C' D' →
      f (E.p 0 (n+bound D)) C' = tree n (g (E.p 0 (bound D)) D')) :
    natOuter C (shift n raw) f = tree n (natOuter D raw g) := by
  let x := E.p 0 (bound D)
  let a := E.plug x 0 raw
  let b := E.number x
  have same : E.p 0 (bound C) = shift n x := freshMatch h 0
  have label : bound C = n+bound D := h
  have e : E.plug (shift n x) 0 (shift n raw) = shift n a := (plug n raw x 0).symm
  have b' : E.number (shift n x) = shift n b := (numberShift n x).symm
  have front := alignNeg h (E.arr b a)
  have hh := rightFrame front b a
  have next := body hh
  unfold natOuter
  dsimp only
  rw [show E.p 0 (bound C) = shift n x from same,e,b',label]
  change _ = tree n (.fresh 0 (E.arr (.number (.slot 0)) raw) (bound D)
    (impF b a (g x (rightF b a (neg (E.arr b a)::D)))))
  simp only [impF,tree,shift]
  exact congrArg (Tree.fresh 0 (E.arr (.number (.slot 0)) (shift n raw)) (n+bound D))
    (congrArg (impF (shift n b) (shift n a)) next)

theorem lineEntries (n : Nat) (d : Line) :
    StockLiteralBitBound.lineExpr (line n d) =
       (StockLiteralBitBound.lineExpr d).map (shift n) := by
  induction d <;> simp_all only [line,StockLiteralBitBound.lineExpr,List.map_cons,List.map_nil,List.map_append]

theorem treeEntries (n : Nat) (t : Tree) :
    StockLiteralBitBound.treeExpr (tree n t) =
      (StockLiteralBitBound.treeExpr t).map (shift n) := by
  induction t <;> simp_all only [tree,StockLiteralBitBound.treeExpr,lineEntries,List.map_cons,List.map_nil,List.map_append]

theorem shiftedPayload (n : Nat) (t : Tree) (m U : Nat)
    (h : ∀ a ∈ StockLiteralBitBound.treeExpr t, units a ≤ m ∧ highest a ≤ U) :
    ∀ a ∈ StockLiteralBitBound.treeExpr (tree n t), units a ≤ m ∧ highest a ≤ n+U := by
  intro a seen
  rw [treeEntries] at seen
  obtain ⟨x,at',rfl⟩ := List.mem_map.mp seen
  have ⟨sz,w⟩ := h x at'
  exact ⟨(size n x).symm ▸ sz, Nat.le_trans (fieldsUpper n x) (Nat.add_le_add_left w n)⟩

#print axioms outerNat
#print axioms shiftedPayload
end StockPAOuterShift
