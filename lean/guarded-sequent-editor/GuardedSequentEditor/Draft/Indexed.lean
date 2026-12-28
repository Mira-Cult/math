import GuardedSequent.CutProof.InternalCheck

/-! A small intrinsic occurrence-indexed fragment over the public CutTree.
The indices pin exactly which row each rule reads. Erasure discards names and
indices, not the ordered bracket or any connective constructor. -/
namespace StockIndexedCutTree

open RichGentzen RichGentzen.Internal RichGentzen.Signed

/-- Root/source and local paths are data, not affine permissions. -/
structure Role where
  source : List Nat
  localPath : List Nat
  deriving DecidableEq, Repr

structure Row where
  role : Role
  sign : Signed
  deriving DecidableEq, Repr

abbrev Frame := List Row
def bracket (C : Frame) : Br := C.map Row.sign

/-- One position, including the required role even for equal printed rows. -/
structure Read (C : Frame) (r : Role) (s : Signed) where
  slot : Nat
  hit : C[slot]? = some ⟨r,s⟩

def readAt (C : Frame) (r : Role) (s : Signed) (i : Nat) : Option (Read C r s) :=
  if h : C[i]? = some ⟨r,s⟩ then some ⟨i,h⟩ else none

@[simp] theorem readAt_isSome (C : Frame) (r : Role) (s : Signed) (i : Nat) :
    (readAt C r s i).isSome = true ↔ C[i]? = some ⟨r,s⟩ := by
  by_cases h : C[i]? = some ⟨r,s⟩ <;> simp [readAt,h]

theorem Read.mem {C : Frame} {r : Role} {s : Signed} (h : Read C r s) :
    s ∈ bracket C :=
  List.mem_map.mpr ⟨⟨r,s⟩, List.mem_of_getElem? h.hit, rfl⟩

/-- Exact ordered pullback; repeat positions are allowed only as read-only
aliases. This fragment keeps each pulled back row's role literally unchanged. -/
inductive ThinMap (C : Frame) : Frame → Type where
  | nil : ThinMap C []
  | cons {r : Role} {s : Signed} {R : Frame} :
      Read C r s → ThinMap C R → ThinMap C (⟨r,s⟩ :: R)

theorem ThinMap.subset {C R : Frame} (ρ : ThinMap C R) : bracket R ⊆ bracket C := by
  induction ρ with
  | nil => simp [bracket]
  | cons h _ ih =>
    intro a ha
    rw [bracket, List.map_cons, List.mem_cons] at ha
    rcases ha with rfl | tail
    · exact h.mem
    · exact ih (show _ ∈ bracket _ from tail)

/-- Heads are intrinsically tied to the actual ordered premise brackets.
Caller-supplied role names are not claimed to come from a source compiler. -/
inductive ITree (k : Nat) : Frame → Type where
  | bot {C r} : Read C r (pos .bot) → ITree k C
  | ident {C r n} (x y : E) :
      Read C r (pos (.ap x y)) → Read C n (neg (.ap x y)) → ITree k C
  | thin {C R} : ThinMap C R → ITree k R → ITree k C
  | cut {C} (a : E) (l r : Role) :
      a.kind k [] = some .fm →
      ITree k (⟨l,neg a⟩::C) → ITree k (⟨r,pos a⟩::C) → ITree k C
  | andT {C r} (a b : E) (l m : Role) :
      Read C r (pos (.conj a b)) →
      ITree k (⟨l,pos a⟩::⟨m,pos b⟩::C) → ITree k C
  | andF {C r} (a b : E) (l m : Role) :
      Read C r (neg (.conj a b)) →
      ITree k (⟨l,neg a⟩::C) → ITree k (⟨m,neg b⟩::C) → ITree k C
  | fresh {C r} (s : Nat) (a : E) (n : Nat) (b : Role) :
      Read C r (neg (.all s a)) → bound (bracket C) ≤ n →
      ITree k (⟨b,neg (E.plug (.p s n) 0 a)⟩::C) → ITree k C
  | betaT {C r} (s : Nat) (a t : E) (b : Role) :
      Read C r (pos (.ap (.abs s a) t)) →
      ITree k (⟨b,pos (E.plug t 0 a)⟩::C) → ITree k C
  | betaF {C r} (s : Nat) (a t : E) (b : Role) :
      Read C r (neg (.ap (.abs s a) t)) →
      ITree k (⟨b,neg (E.plug t 0 a)⟩::C) → ITree k C

namespace ITree

def erase {k : Nat} {C : Frame} : ITree k C → CutTree
  | .bot _ => .bot
  | .ident x y _ _ => .clash x y
  | @ITree.thin _ _ R _ p => .thin (bracket R) p.erase
  | .cut a _ _ _ l r => .cut a l.erase r.erase
  | .andT a b _ _ _ p => .andT a b p.erase
  | .andF a b _ _ _ l r => .andF a b l.erase r.erase
  | .fresh s a n _ _ _ p => .fresh s a n p.erase
  | .betaT s a t _ _ p => .betaT s a t p.erase
  | .betaF s a t _ _ p => .betaF s a t p.erase

@[simp] theorem bracket_cons (a : Row) (C : Frame) : bracket (a::C) = a.sign :: bracket C := rfl

theorem erase_check {k : Nat} {C : Frame} (p : ITree k C) :
    p.erase.check k (bracket C) = true := by
  induction p with
  | bot h => simp [erase,CutTree.check,h.mem]
  | ident x y h g => simp [erase,CutTree.check,h.mem,g.mem]
  | thin ρ p ih =>
    simpa only [erase,CutTree.check,ih,Bool.and_true,List.all_eq_true,decide_eq_true_eq]
      using (fun (a : Signed) (ha : a ∈ bracket _) => ρ.subset ha)
  | cut a l r h p q ih jh => simpa [erase,CutTree.check,h] using And.intro ih jh
  | andT a b l m h p ih => simpa [erase,CutTree.check,h.mem] using ih
  | andF a b l m h p q ih jh =>
    simpa [erase,CutTree.check,h.mem] using And.intro ih jh
  | fresh s a n b h hc p ih => simpa [erase,CutTree.check,h.mem,hc] using ih
  | betaT s a t b h p ih => simpa [erase,CutTree.check,h.mem] using ih
  | betaF s a t b h p ih => simpa [erase,CutTree.check,h.mem] using ih

theorem erase_audit {k : Nat} {C : Frame} (ok : well k (bracket C) = true) (p : ITree k C) :
    p.erase.audit k (bracket C) = true := by
  simp [CutTree.audit, ok, p.erase_check]

end ITree

namespace Smoke

def old : Role := ⟨[0], []⟩
def shadow : Role := ⟨[1], []⟩
def goal : Role := ⟨[], [0]⟩
def child : Role := ⟨[], [1]⟩
def head : E := .p 1 0
def atom : E := .ap head .zero

def twins : Frame := [⟨old,pos atom⟩,⟨shadow,pos atom⟩,⟨goal,neg atom⟩]
def readOld : Read twins old (pos atom) := ⟨0,rfl⟩
def readShadow : Read twins shadow (pos atom) := ⟨1,rfl⟩
def readGoal : Read twins goal (neg atom) := ⟨2,rfl⟩
def byOld : ITree 2 twins := .ident head .zero readOld readGoal
def byShadow : ITree 2 twins := .ident head .zero readShadow readGoal

-- Same public proof bytes, different exact protected role.
example : byOld.erase = byShadow.erase := rfl
example : (readAt twins old (pos atom) 1).isNone = true := by decide
example : (readAt twins old (pos atom) 0).isSome = true := by decide
example : (readAt twins shadow (pos atom) 1).isSome = true := by decide
example : byOld.erase.audit 2 (bracket twins) = true := by decide

def small : Frame := [⟨shadow,pos atom⟩,⟨goal,neg atom⟩]
def keepShadow : ThinMap twins small := .cons readShadow (.cons readGoal .nil)
def thinTest : ITree 2 twins :=
  .thin keepShadow (.ident head .zero (r := shadow) (n := goal) ⟨0,rfl⟩ ⟨1,rfl⟩)
example : thinTest.erase.audit 2 (bracket twins) = true := by decide

def betaBody : E := .ap (head.up 0) (.slot 0)
def betaFrame : Frame := [⟨old,pos (.ap (.abs 0 betaBody) .zero)⟩,⟨goal,neg atom⟩]
def betaTest : ITree 2 betaFrame :=
  .betaT 0 betaBody .zero child (r := old) ⟨0,rfl⟩
    (.ident head .zero (r := child) (n := goal) ⟨0,rfl⟩ ⟨2,rfl⟩)
example : betaTest.erase.audit 2 (bracket betaFrame) = true := by decide

def pairFrame : Frame := [⟨old,pos (.conj atom atom)⟩,⟨goal,neg (.conj atom atom)⟩]
def pairTest : ITree 2 pairFrame :=
  .andF atom atom child shadow (r := goal) ⟨1,rfl⟩
    (.andT atom atom old shadow (r := old) ⟨1,rfl⟩
      (.ident head .zero (r := old) (n := child) ⟨0,rfl⟩ ⟨2,rfl⟩))
    (.andT atom atom old child (r := old) ⟨1,rfl⟩
      (.ident head .zero (r := child) (n := shadow) ⟨1,rfl⟩ ⟨2,rfl⟩))
example : pairTest.erase.audit 2 (bracket pairFrame) = true := by decide

def cutTest : ITree 2 twins :=
  .cut atom child child (by decide)
    (.ident head .zero (r := old) (n := child) ⟨1,rfl⟩ ⟨0,rfl⟩)
    (.ident head .zero (r := child) (n := goal) ⟨0,rfl⟩ ⟨3,rfl⟩)
example : cutTest.erase.audit 2 (bracket twins) = true := by decide

def freshFrame : Frame := [⟨old,neg (.all 0 betaBody)⟩,⟨goal,pos .bot⟩]
def freshTest : ITree 2 freshFrame :=
  .fresh 0 betaBody (bound (bracket freshFrame)) child (r := old) ⟨0,rfl⟩ (Nat.le_refl _)
    (.bot (r := goal) ⟨2,rfl⟩)
example : freshTest.erase.audit 2 (bracket freshFrame) = true := by decide

def betaFFrame : Frame := [⟨old,neg (.ap (.abs 0 betaBody) .zero)⟩,⟨goal,pos atom⟩]
def betaFTest : ITree 2 betaFFrame :=
  .betaF 0 betaBody .zero child (r := old) ⟨0,rfl⟩
    (.ident head .zero (r := goal) (n := child) ⟨2,rfl⟩ ⟨0,rfl⟩)
example : betaFTest.erase.audit 2 (bracket betaFFrame) = true := by decide

end Smoke

#print axioms ITree.erase_check
#print axioms ITree.erase_audit
end StockIndexedCutTree

