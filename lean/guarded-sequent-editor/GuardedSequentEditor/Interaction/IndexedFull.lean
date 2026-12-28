import GuardedSequentEditor.Draft.Indexed

/-! Full intrinsic occurrence-indexed input tree and arithmetic lines.
Imports the previous checked checkpoint rather than replacing it. -/
namespace StockIndexedCutTree.Full

open RichGentzen RichGentzen.Internal RichGentzen.Signed
open StockIndexedCutTree (Role Row Frame bracket Read readAt ThinMap)

/-- Intrinsic endpoint indices enforce the real midpoint of Trans and the
successor endpoints of Inj. Only Hyp reads an ambient row. -/
inductive ILine (k : Nat) (C : Frame) : E → E → Type where
  | hyp {r : Role} (x y : E) : Read C r (pos (.eq x y)) → ILine k C x y
  | refl (x : E) : x.kind k [] = some (.obj 0) → ILine k C x x
  | sym {x y} : ILine k C x y → ILine k C y x
  | trans {x y z} : ILine k C x y → ILine k C y z → ILine k C x z
  | succ {x y} : ILine k C x y → ILine k C (.succ x) (.succ y)
  | add {x y u v} : ILine k C x y → ILine k C u v → ILine k C (.add x u) (.add y v)
  | mul {x y u v} : ILine k C x y → ILine k C u v → ILine k C (.mul x u) (.mul y v)
  | inj (x y : E) : ILine k C (.succ x) (.succ y) → ILine k C x y
  | addZ (x : E) : x.kind k [] = some (.obj 0) → ILine k C (.add x .zero) x
  | addS (x y : E) : x.kind k [] = some (.obj 0) → y.kind k [] = some (.obj 0) →
      ILine k C (.add x (.succ y)) (.succ (.add x y))
  | mulZ (x : E) : x.kind k [] = some (.obj 0) → ILine k C (.mul x .zero) .zero
  | mulS (x y : E) : x.kind k [] = some (.obj 0) → y.kind k [] = some (.obj 0) →
      ILine k C (.mul x (.succ y)) (.add (.mul x y) x)

namespace ILine

def hypAt (k : Nat) (C : Frame) (r : Role) (x y : E) (i : Nat) : Option (ILine k C x y) :=
  (readAt C r (pos (.eq x y)) i).map (ILine.hyp x y)

theorem hypAt_isSome (k : Nat) (C : Frame) (r : Role) (x y : E) (i : Nat) :
    (hypAt k C r x y i).isSome = true ↔ C[i]? = some ⟨r,pos (.eq x y)⟩ := by
  simp [hypAt]

def erase {k C x y} : ILine k C x y → Line
  | .hyp x y _ => .hyp x y
  | .refl x _ => .refl x
  | .sym d => .sym d.erase
  | .trans d e => .trans d.erase e.erase
  | .succ d => .succ d.erase
  | .add d e => .add d.erase e.erase
  | .mul d e => .mul d.erase e.erase
  | .inj x y d => .inj x y d.erase
  | .addZ x _ => .addZ x
  | .addS x y _ _ => .addS x y
  | .mulZ x _ => .mulZ x
  | .mulS x y _ _ => .mulS x y

def hypotheses {k C x y} : ILine k C x y → List (Role × Nat)
  | @ILine.hyp _ _ r _ _ q => [(r,q.slot)]
  | .sym d | .succ d | .inj _ _ d => d.hypotheses
  | .trans d e | .add d e | .mul d e => d.hypotheses ++ e.hypotheses
  | .refl .. | .addZ .. | .addS .. | .mulZ .. | .mulS .. => []

@[simp] theorem erase_ends {k C x y} (d : ILine k C x y) : d.erase.ends = (x,y) := by
  induction d <;> simp_all [erase,Line.ends]

theorem erase_check {k C x y} (d : ILine k C x y) : d.erase.check k (bracket C) = true := by
  induction d with
  | hyp x y h => simp [erase,Line.check,h.mem]
  | refl x h => simp [erase,Line.check,h]
  | sym d ih => simpa [erase,Line.check] using ih
  | trans d e ih jh => simp [erase,Line.check,ih,jh]
  | succ d ih => simpa [erase,Line.check] using ih
  | add d e ih jh => simp [erase,Line.check,ih,jh]
  | mul d e ih jh => simp [erase,Line.check,ih,jh]
  | inj x y d ih => simp [erase,Line.check,ih]
  | addZ x h => simp [erase,Line.check,h]
  | addS x y h j => simp [erase,Line.check,h,j]
  | mulZ x h => simp [erase,Line.check,h]
  | mulS x y h j => simp [erase,Line.check,h,j]

theorem sound {k C x y} (d : ILine k C x y) : NumEq k (bracket C) x y := by
  simpa using Line.sound d.erase_check

end ILine

/-- All 14 public CutTree heads, with an ordered frame at every premise. -/
inductive ITree (k : Nat) : Frame → Type where
  | bot {C r} : Read C r (pos .bot) → ITree k C
  | ident {C r n} (x y : E) :
      Read C r (pos (.ap x y)) → Read C n (neg (.ap x y)) → ITree k C
  | clashE {C r x y} : ILine k C x y → Read C r (neg (.eq x y)) → ITree k C
  | impossible {C} (x : E) : ILine k C (.succ x) .zero → ITree k C
  | notT {C r} (a : E) (b : Role) :
      Read C r (pos (.neg a)) → ITree k (⟨b,neg a⟩::C) → ITree k C
  | notF {C r} (a : E) (b : Role) :
      Read C r (neg (.neg a)) → ITree k (⟨b,pos a⟩::C) → ITree k C
  | andT {C r} (a b : E) (l m : Role) :
      Read C r (pos (.conj a b)) →
      ITree k (⟨l,pos a⟩::⟨m,pos b⟩::C) → ITree k C
  | andF {C r} (a b : E) (l m : Role) :
      Read C r (neg (.conj a b)) →
      ITree k (⟨l,neg a⟩::C) → ITree k (⟨m,neg b⟩::C) → ITree k C
  | allT {C r} (s : Nat) (a t : E) (b : Role) :
      Read C r (pos (.all s a)) → t.kind k [] = some (.obj s) →
      ITree k (⟨b,pos (E.plug t 0 a)⟩::C) → ITree k C
  | fresh {C r} (s : Nat) (a : E) (n : Nat) (b : Role) :
      Read C r (neg (.all s a)) → bound (bracket C) ≤ n →
      ITree k (⟨b,neg (E.plug (.p s n) 0 a)⟩::C) → ITree k C
  | betaT {C r} (s : Nat) (a t : E) (b : Role) :
      Read C r (pos (.ap (.abs s a) t)) →
      ITree k (⟨b,pos (E.plug t 0 a)⟩::C) → ITree k C
  | betaF {C r} (s : Nat) (a t : E) (b : Role) :
      Read C r (neg (.ap (.abs s a) t)) →
      ITree k (⟨b,neg (E.plug t 0 a)⟩::C) → ITree k C
  | thin {C R} : ThinMap C R → ITree k R → ITree k C
  | cut {C} (a : E) (l r : Role) :
      a.kind k [] = some .fm →
      ITree k (⟨l,neg a⟩::C) → ITree k (⟨r,pos a⟩::C) → ITree k C

namespace ITree

def erase {k : Nat} {C : Frame} : ITree k C → CutTree
  | .bot _ => .bot
  | .ident x y _ _ => .clash x y
  | .clashE d _ => .clashE d.erase
  | .impossible x d => .impossible x d.erase
  | .notT a _ _ p => .notT a p.erase
  | .notF a _ _ p => .notF a p.erase
  | .andT a b _ _ _ p => .andT a b p.erase
  | .andF a b _ _ _ l r => .andF a b l.erase r.erase
  | .allT s a t _ _ _ p => .allT s a t p.erase
  | .fresh s a n _ _ _ p => .fresh s a n p.erase
  | .betaT s a t _ _ p => .betaT s a t p.erase
  | .betaF s a t _ _ p => .betaF s a t p.erase
  | @ITree.thin _ _ R _ p => .thin (bracket R) p.erase
  | .cut a _ _ _ l r => .cut a l.erase r.erase

theorem erase_check {k : Nat} {C : Frame} (p : ITree k C) :
    p.erase.check k (bracket C) = true := by
  induction p with
  | bot h => simp [erase,CutTree.check,h.mem]
  | ident x y h g => simp [erase,CutTree.check,h.mem,g.mem]
  | clashE d h => simp [erase,CutTree.check,d.erase_check,h.mem]
  | impossible x d => simp [erase,CutTree.check,d.erase_check]
  | notT a b h p ih => simpa [erase,CutTree.check,h.mem] using ih
  | notF a b h p ih => simpa [erase,CutTree.check,h.mem] using ih
  | andT a b l m h p ih => simpa [erase,CutTree.check,h.mem] using ih
  | andF a b l m h p q ih jh =>
    simpa [erase,CutTree.check,h.mem] using And.intro ih jh
  | allT s a t b h hc p ih => simpa [erase,CutTree.check,h.mem,hc] using ih
  | fresh s a n b h hc p ih => simpa [erase,CutTree.check,h.mem,hc] using ih
  | betaT s a t b h p ih => simpa [erase,CutTree.check,h.mem] using ih
  | betaF s a t b h p ih => simpa [erase,CutTree.check,h.mem] using ih
  | thin ρ p ih =>
    simpa only [erase,CutTree.check,ih,Bool.and_true,List.all_eq_true,decide_eq_true_eq]
      using (fun (a : Signed) (ha : a ∈ bracket _) => ρ.subset ha)
  | cut a l r h p q ih jh => simpa [erase,CutTree.check,h] using And.intro ih jh

theorem erase_audit {k : Nat} {C : Frame} (ok : well k (bracket C) = true) (p : ITree k C) :
    p.erase.audit k (bracket C) = true := by
  simp [CutTree.audit,ok,p.erase_check]

/-- The checkpoint remains a literal sublanguage. -/
def fromSmall {k : Nat} {C : Frame} : StockIndexedCutTree.ITree k C → ITree k C
  | .bot h => .bot h
  | .ident x y h g => .ident x y h g
  | .thin m p => .thin m (fromSmall p)
  | .cut a l r h p q => .cut a l r h (fromSmall p) (fromSmall q)
  | .andT a b l m h p => .andT a b l m h (fromSmall p)
  | .andF a b l m h p q => .andF a b l m h (fromSmall p) (fromSmall q)
  | .fresh s a n b h hc p => .fresh s a n b h hc (fromSmall p)
  | .betaT s a t b h p => .betaT s a t b h (fromSmall p)
  | .betaF s a t b h p => .betaF s a t b h (fromSmall p)

theorem fromSmall_erase {k : Nat} {C : Frame} (p : StockIndexedCutTree.ITree k C) :
    (fromSmall p).erase = p.erase := by
  induction p <;> simp_all [fromSmall,erase,StockIndexedCutTree.ITree.erase]

end ITree

namespace Smoke

open StockIndexedCutTree.Smoke (old shadow goal child head atom betaBody)

def x : E := .add .zero .zero
def y : E := .zero
def equationFrame : Frame :=
  [⟨old,pos (.eq x y)⟩,⟨shadow,pos (.eq x y)⟩,⟨goal,neg (.eq x y)⟩,⟨child,neg (.eq x y)⟩]

def leftEq : ILine 2 equationFrame x y := .hyp x y (r := old) ⟨0,rfl⟩
def rightEq : ILine 2 equationFrame x y := .hyp x y (r := shadow) ⟨1,rfl⟩
def leftLoop : ILine 2 equationFrame x x := .trans leftEq (.sym leftEq)
def rightLoop : ILine 2 equationFrame x x := .trans rightEq (.sym rightEq)

example : leftEq.erase = rightEq.erase := rfl
example : leftLoop.erase = rightLoop.erase := rfl
example : leftLoop.hypotheses = [(old,0),(old,0)] := rfl
example : rightLoop.hypotheses = [(shadow,1),(shadow,1)] := rfl
example : (ILine.hypAt 2 equationFrame old x y 1).isNone = true := by decide
example : (ILine.hypAt 2 equationFrame old x y 0).isSome = true := by decide
example : (ILine.hypAt 2 equationFrame shadow x y 1).isSome = true := by decide
example : (ILine.hypAt 2 equationFrame old y x 0).isNone = true := by decide
example : (ILine.hypAt 2 equationFrame old x y 4).isNone = true := by decide
example : (readAt equationFrame goal (neg (.eq x y)) 3).isNone = true := by decide

def closeEq : ITree 2 equationFrame := .clashE leftEq (r := goal) ⟨2,rfl⟩
def closeOtherEq : ITree 2 equationFrame := .clashE rightEq (r := child) ⟨3,rfl⟩
example : closeEq.erase = closeOtherEq.erase := rfl
example : closeEq.erase.audit 2 (bracket equationFrame) = true := by decide

def reducedEqFrame : Frame := [⟨shadow,pos (.eq x y)⟩,⟨child,neg (.eq x y)⟩]
def reducedEqMap : ThinMap equationFrame reducedEqFrame :=
  .cons (r := shadow) ⟨1,rfl⟩ (.cons (r := child) ⟨3,rfl⟩ .nil)
def closeAfterThin : ITree 2 equationFrame :=
  .thin reducedEqMap (.clashE (.hyp x y (r := shadow) ⟨0,rfl⟩) (r := child) ⟨1,rfl⟩)
example : closeAfterThin.erase.audit 2 (bracket equationFrame) = true := by decide
-- Thin kept the equal-printed shadow at slot 0, not the dropped old role.
example : (ILine.hypAt 2 reducedEqFrame old x y 0).isNone = true := by decide
example : (ILine.hypAt 2 reducedEqFrame shadow x y 0).isSome = true := by decide

def impossibleFrame : Frame := [⟨old,pos (.eq (.succ .zero) .zero)⟩]
def impossibleTest : ITree 2 impossibleFrame :=
  .impossible .zero (.hyp (.succ .zero) .zero (r := old) ⟨0,rfl⟩)
example : impossibleTest.erase.audit 2 (bracket impossibleFrame) = true := by decide

def negateFrame : Frame := [⟨old,pos (.neg atom)⟩,⟨goal,neg (.neg atom)⟩]
def negateTest : ITree 2 negateFrame :=
  .notT atom child (r := old) ⟨0,rfl⟩
    (.notF atom shadow (r := goal) ⟨2,rfl⟩
      (.ident head .zero (r := shadow) (n := child) ⟨0,rfl⟩ ⟨1,rfl⟩))
example : negateTest.erase.audit 2 (bracket negateFrame) = true := by decide

def allFrame : Frame := [⟨old,pos (.all 0 betaBody)⟩,⟨goal,neg atom⟩]
def allTest : ITree 2 allFrame :=
  .allT 0 betaBody .zero child (r := old) ⟨0,rfl⟩ (by decide)
    (.ident head .zero (r := child) (n := goal) ⟨0,rfl⟩ ⟨2,rfl⟩)
example : allTest.erase.audit 2 (bracket allFrame) = true := by decide

def reflZero : ILine 2 [] .zero .zero := .refl .zero (by decide)
def plusZero : ILine 2 [] (.add .zero .zero) .zero := .addZ .zero (by decide)
def plusSucc : ILine 2 [] (.add .zero (.succ .zero)) (.succ (.add .zero .zero)) :=
  .addS .zero .zero (by decide) (by decide)
def mulZero : ILine 2 [] (.mul .zero .zero) .zero := .mulZ .zero (by decide)
def mulSucc : ILine 2 [] (.mul .zero (.succ .zero)) (.add (.mul .zero .zero) .zero) :=
  .mulS .zero .zero (by decide) (by decide)
def allArithmetic : ILine 2 []
    (.mul (.add (.add .zero .zero) .zero) (.mul .zero (.succ .zero)))
    (.mul (.add .zero .zero) (.add (.mul .zero .zero) .zero)) :=
  .mul (.add (.inj _ _ (.succ (.trans plusZero reflZero))) reflZero) mulSucc

example : (allArithmetic.erase.check 2 [] && plusSucc.erase.check 2 [] &&
    mulZero.erase.check 2 []) = true := by decide
example : allArithmetic.hypotheses = [] := rfl

end Smoke

#print axioms ILine.hypAt_isSome
#print axioms ILine.erase_ends
#print axioms ILine.erase_check
#print axioms ILine.sound
#print axioms ITree.erase_check
#print axioms ITree.erase_audit
#print axioms ITree.fromSmall_erase
end StockIndexedCutTree.Full

