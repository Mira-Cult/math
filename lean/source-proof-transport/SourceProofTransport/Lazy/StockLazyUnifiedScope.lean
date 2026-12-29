import SourceProofTransport.Lazy.StockLazyUnifiedCommand

set_option warningAsError true

namespace StockLazyUnifiedCommand
open RichGentzen RichGentzen.Signed RichGentzen.Internal StockIndexedCutTree
open StockScopeReady

universe u
variable {Code : Frame → Type u}

def codeTransport {C D : Frame} (h : C = D) (p : Code C) : Code D := h ▸ p

/-- Scope enters only the selected head. The shift wraps each child
without opening it. The Fresh case extends the same nominal overlay
rather than inventing a nominal unconnected to the mapped roof. -/
def Instr.paintHead {k : Nat} (R : Ren k) {F : Frame} (p : Instr Code k F)
    (shift : ∀ (B : Ren k) {D}, Code D → Code (mapFrame B D)) :
    Instr Code k (mapFrame R F) :=
  match p with
  | .bot h => .bot (readMap R h)
  | .ident x y h j => .ident (paint (lookup R) x) (paint (lookup R) y) (readMap R h) (readMap R j)
  | .clashE d h => .clashE (lineMap R d) (readMap R h)
  | .impossible x d => .impossible (paint (lookup R) x) (lineMap R d)
  | .notT a b h q => .notT (paint (lookup R) a) b (readMap R h) (shift R q)
  | .notF a b h q => .notF (paint (lookup R) a) b (readMap R h) (shift R q)
  | .andT a b l m h q =>
      .andT (paint (lookup R) a) (paint (lookup R) b) l m (readMap R h) (shift R q)
  | .andF a b l m h q v =>
      .andF (paint (lookup R) a) (paint (lookup R) b) l m (readMap R h) (shift R q) (shift R v)
  | .allT s a t b r h q =>
      Instr.allT s (paint (lookup R) a) (paint (lookup R) t) b (readMap R r) (paint_kind R h)
        (codeTransport (by
          change (⟨b, pos (paint (lookup R) (E.plug t 0 a))⟩ :: mapFrame R _) = _
          rw [paintPlug]) (shift R q))
  | .fresh s a n b r h q =>
      let m := bound (bracket (mapFrame R F))
      let e := Binding.nominal k s n m
      let q' := shift (e::R) q
      let sub := codeTransport (by
        have bodyRoof := room r.mem h
        have op := paintBorn R e a bodyRoof
        have frame := map_unchanged e R F h
        have expr : paint (lookup (e::R)) (E.plug (.p s n) 0 a) =
            E.plug (.p s m) 0 (paint (lookup R) a) := op
        change (⟨b, neg (paint (lookup (e::R)) (E.plug (.p s n) 0 a))⟩ :: mapFrame (e::R) F) = _
        rw [expr,frame]) q'
      Instr.fresh s (paint (lookup R) a) m b (readMap R r) (Nat.le_refl _) sub
  | .betaT s a t b r q =>
      Instr.betaT s (paint (lookup R) a) (paint (lookup R) t) b (readMap R r)
        (codeTransport (by
          change (⟨b, pos (paint (lookup R) (E.plug t 0 a))⟩ :: mapFrame R _) = _
          rw [paintPlug]) (shift R q))
  | .betaF s a t b r q =>
      Instr.betaF s (paint (lookup R) a) (paint (lookup R) t) b (readMap R r)
        (codeTransport (by
          change (⟨b, neg (paint (lookup R) (E.plug t 0 a))⟩ :: mapFrame R _) = _
          rw [paintPlug]) (shift R q))
  | .thin mp q => .thin (thinMap R mp) (shift R q)
  | .cut a l r h q v =>
      .cut (paint (lookup R) a) l r (paint_kind R h) (shift R q) (shift R v)


theorem pictureTransport {k : Nat} {C D : Frame} (h : C = D) (p : Code C)
    (f : ∀ {F}, Code F → StockReadyAll.SourceTree k F) :
    f (codeTransport h p) = transport h (f p) := by cases h; rfl

theorem paintHeadPicture {k : Nat} {F : Frame} (R : Ren k) (p : Instr Code k F)
    (shift : ∀ (B : Ren k) {D}, Code D → Code (mapFrame B D))
    (f : ∀ {D}, Code D → StockReadyAll.SourceTree k D)
    (exactShift : ∀ (B : Ren k) {D} (q : Code D), f (shift B q) = treeMap B (f q)) :
    (p.paintHead R shift).picture f = treeMap R (p.picture f) := by
  cases p with
  | cut a l r h p q =>
    change Full.ITree.cut _ l r (paint_kind R h) (f (shift R p)) (f (shift R q)) = _
    erw [exactShift R p,exactShift R q]
    try rfl
  | andT a b l r h p =>
    change Full.ITree.andT _ _ l r (readMap R h) (f (shift R p)) = _
    erw [exactShift R p]
    try rfl
  | andF a b l r h p q =>
    change Full.ITree.andF _ _ l r (readMap R h) (f (shift R p)) (f (shift R q)) = _
    erw [exactShift R p,exactShift R q]
    try rfl
  | notT a r h p =>
    change Full.ITree.notT _ r (readMap R h) (f (shift R p)) = _
    erw [exactShift R p]
    try rfl
  | notF a r h p =>
    change Full.ITree.notF _ r (readMap R h) (f (shift R p)) = _
    erw [exactShift R p]
    try rfl
  | _ => first | rfl | simp only [Instr.paintHead,Instr.picture,treeMap,pictureTransport,exactShift]

#print axioms paintHeadPicture
end StockLazyUnifiedCommand
