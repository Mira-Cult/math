import SourceProofTransport.Indexed.StockIndexedLazyStructural
import SourceProofTransport.Lazy.StockLazyCutSentinel

set_option warningAsError true

namespace StockLazyStructuralRun
open Z3Source RichGentzen RichGentzen.Signed RichGentzen.Internal StockIndexedCutTree
open StockTheoryLeafEnvelope (Root Cursor moveWith nominal)
open StockLazyShellLocal
open StockLazyRun (Cmd Action Env)
open StockIndexedCutTree.Full.Graft.LazyStructural (buildView childCursor0 weakenL weakenR contractL contractR)

inductive Side where | left | right

def Side.orig (s : Side) (i : Nat) (p : Pf) : Pf :=
  match s with
  | .left => .unfocusL i p
  | .right => .unfocusR i p

def Side.seq (s : Side) (active other : List Fm) : Seq :=
  match s with
  | .left => ⟨active,other⟩
  | .right => ⟨other,active⟩

structure Place {α : Type} (i : Nat) (a : α) (before after : List α) where
  pre : List α
  tail : List α
  length : pre.length = i
  beforeShape : before = pre++tail
  afterShape : after = pre++a::tail

def place {α : Type} {i : Nat} {a : α} {before after : List α}
    (h : insertAt? i a before = some after) : Place i a before after := by
  cases i with
  | zero => exact ⟨[],before,rfl,rfl,(Option.some.inj h).symm⟩
  | succ j =>
    cases before with
    | nil => simp [insertAt?] at h
    | cons b rest =>
      cases e : insertAt? j a rest with
      | none => simp [insertAt?,e] at h
      | some r =>
        let past := place e
        have hz : b::r = after := by simpa [insertAt?,e] using h
        exact ⟨b::past.pre,past.tail,congrArg Nat.succ past.length,
          congrArg (b::·) past.beforeShape,hz.symm.trans (congrArg (b::·) past.afterShape)⟩
termination_by i

structure FocusInput (c : Ctx) (s : Side) (i : Nat) (p : Pf) (q : Seq) where
  formula : Fm
  pre : List Fm
  tail : List Fm
  other : List Fm
  position : pre.length = i
  inferred : infer c p = some (s.seq (formula::(pre++tail)) other)
  root : q = s.seq (pre++formula::tail) other

def focusInput {c : Ctx} {s : Side} {i : Nat} {p : Pf} {q : Seq}
    (h : infer c (s.orig i p) = some q) : FocusInput c s i p q := by
  cases e : infer c p with
  | none => cases s <;> simp [Side.orig,infer,e] at h
  | some u =>
    rcases u with ⟨g,d⟩
    cases s with
    | left =>
      cases g with
      | nil => simp [Side.orig,infer,e] at h
      | cons a rest =>
        cases ins : insertAt? i a rest with
        | none => simp [Side.orig,infer,e,ins] at h
        | some g' =>
          let k := place ins
          have result : (⟨g',d⟩ : Seq) = q := by simpa [Side.orig,infer,e,ins] using h
          let mkL := fun xs : List Fm => Z3Source.Seq.mk (a::xs) d
          let outL := fun xs : List Fm => Z3Source.Seq.mk xs d
          exact ⟨a,k.pre,k.tail,d,k.length,e.trans (congrArg some (congrArg mkL k.beforeShape)),
            result.symm.trans (congrArg outL k.afterShape)⟩
    | right =>
      cases d with
      | nil => simp [Side.orig,infer,e] at h
      | cons a rest =>
        cases ins : insertAt? i a rest with
        | none => simp [Side.orig,infer,e,ins] at h
        | some d' =>
          let k := place ins
          have result : (⟨g,d'⟩ : Seq) = q := by simpa [Side.orig,infer,e,ins] using h
          let mkR := fun xs : List Fm => Z3Source.Seq.mk g (a::xs)
          let outR := fun xs : List Fm => Z3Source.Seq.mk g xs
          exact ⟨a,k.pre,k.tail,g,k.length,e.trans (congrArg some (congrArg mkR k.beforeShape)),
            result.symm.trans (congrArg outR k.afterShape)⟩

/-- Reuse the actual same physical occurrence after pulling it back to
the first position of its lateral segment. -/
def pullToFront (x : Row) (P D : Frame) : ThinMap (P++x::D) (x::(P++D)) :=
  .cons ⟨P.length,by simp⟩ (Thin.drop x P D)

def keepPrefix {C D : Frame} (P : Frame) (m : ThinMap C D) : ThinMap (P++C) (P++D) :=
  match P with
  | [] => m
  | x::xs => .cons ⟨0,rfl⟩ (Thin.front x (keepPrefix xs m))

def Side.base (s : Side) (u : Cursor) (other : List Fm) : Br :=
  match s with
  | .left => sideG u
  | .right => sideG u ++ sideL u other

def Side.body (s : Side) (u : Cursor) (active : List Fm) : Br :=
  match s with
  | .left => sideL u active
  | .right => sideR u active

def Side.rest (s : Side) (u : Cursor) (tail other : List Fm) : Br :=
  match s with
  | .left => sideL u tail ++ sideR u other
  | .right => sideR u tail

def Side.sign (s : Side) (u : Cursor) (a : Fm) : Signed :=
  match s with
  | .left => pos (form (nominal u.binders) a)
  | .right => neg (form (nominal u.binders) a)

theorem Side.parentRoof (s : Side) (u : Cursor) (a : Fm) (pre tail other : List Fm) :
    StockNominalShells.bracket (nominal u.binders) u.ctx (s.seq (pre++a::tail) other) =
      s.base u other ++ s.body u pre ++ s.sign u a :: s.rest u tail other := by
  cases s <;> simp [Side.seq,Side.base,Side.body,Side.sign,Side.rest,StockNominalShells.bracket,
    sideG,sideL,sideR,List.append_assoc]

theorem Side.childRoof (s : Side) (u : Cursor) (a : Fm) (pre tail other : List Fm) :
    StockNominalShells.bracket (nominal u.binders) u.ctx (s.seq (a::(pre++tail)) other) =
      s.base u other ++ s.sign u a :: (s.body u pre ++ s.rest u tail other) := by
  cases s <;> simp [Side.seq,Side.base,Side.body,Side.sign,Side.rest,StockNominalShells.bracket,
    sideG,sideL,sideR,List.append_assoc]

def unfocusViewWith {R : Root} {k : Nat} {F : Frame} (u : Handle R k F) (s : Side) (i : Nat)
    (p : Pf) (tag : u.source.cursor.proof = s.orig i p)
    (z : FocusInput u.source.cursor.ctx s i p u.source.header) : View R k F := by
  let B := s.base u.source.cursor z.other
  let P := s.body u.source.cursor z.pre
  let M := s.sign u.source.cursor z.formula
  let D := s.rest u.source.cursor z.tail z.other
  have fRoof : bracket F = B++(P++M::D) :=
    u.frame.trans ((congrArg (StockNominalShells.bracket (nominal u.source.cursor.binders) u.source.cursor.ctx)
      z.root).trans (by simpa only [List.append_assoc] using s.parentRoof u.source.cursor z.formula z.pre z.tail z.other))
  obtain ⟨Bf,U,bf,bEq,uEq⟩ := splitFrame B (P++M::D) fRoof
  obtain ⟨Pf,V,pf,pEq,vEq⟩ := splitFrame P (M::D) uEq
  cases V with
  | nil => simp [bracket] at vEq
  | cons x Df =>
    have shape : x.sign = M ∧ bracket Df = D := by
      simpa only [StockIndexedCutTree.ITree.bracket_cons,List.cons.injEq] using vEq
    have eq : F = Bf++(Pf++x::Df) := bf.trans (congrArg (Bf++·) pf)
    let th : ThinMap F (Bf++x::(Pf++Df)) :=
      Eq.mpr (congrArg (fun os => ThinMap os (Bf++x::(Pf++Df))) eq)
        (keepPrefix Bf (pullToFront x Pf Df))
    let q := s.seq (z.formula :: (z.pre++z.tail)) z.other
    have hop : moveWith (fun _ => some u.source.header) u.source.cursor 0 =
        some (childCursor0 u.source.cursor p) := by
      cases s <;> simp [moveWith,tag,Side.orig,childCursor0]
    have aim : bracket (Bf++x::(Pf++Df)) =
        StockNominalShells.bracket (nominal u.source.cursor.binders) u.source.cursor.ctx q := by
      rw [show StockNominalShells.bracket (nominal u.source.cursor.binders) u.source.cursor.ctx q =
        B++M::(P++D) from s.childRoof u.source.cursor z.formula z.pre z.tail z.other]
      simp only [bracketApp,StockIndexedCutTree.ITree.bracket_cons,bEq,pEq,shape.1,shape.2]
    exact buildView u p q hop z.inferred th aim

def unfocusView {R : Root} {k : Nat} {F : Frame} (u : Handle R k F) (s : Side) (i : Nat)
    (p : Pf) (tag : u.source.cursor.proof = s.orig i p) : View R k F :=
  unfocusViewWith u s i p tag (focusInput (tag ▸ u.source.checked))

theorem unfocusView_ofInput {R : Root} {k : Nat} {F : Frame} (u : Handle R k F) (s : Side) (i : Nat)
    (p : Pf) (tag : u.source.cursor.proof = s.orig i p)
    (z : FocusInput u.source.cursor.ctx s i p u.source.header)
    (eq : focusInput (tag ▸ u.source.checked) = z) :
    unfocusView u s i p tag = unfocusViewWith u s i p tag z :=
  congrArg (unfocusViewWith u s i p tag) eq

/-- Only the named authored structural heads are added. In particular,
duplicates in Ctr are identical readonly captured values, not two receipts. -/
def next {R : Root} {k : Nat} {C : Frame} (hk : 1 < k) : Cmd R k C → Action R k C
  | .source h g =>
    match e : h.source.cursor.proof with
    | .wkL a p => .reveal (.pull (weakenL h a p e) g)
    | .wkR a p => .reveal (.pull (weakenR h a p e) g)
    | .unfocusL i p => .reveal (.pull (unfocusView h .left i p e) g)
    | .unfocusR i p => .reveal (.pull (unfocusView h .right i p e) g)
    | .ctrL p => .reveal (.pull (contractL h p e) g)
    | .ctrR p => .reveal (.pull (contractR h p e) g)
    | .id a => .go (StockLazyWeakId.idPlay h g a e)
    | _ => StockLazyRun.next hk (.source h g)
  | j => StockLazyRun.next hk j

#print axioms unfocusView
#print axioms next

end StockLazyStructuralRun
