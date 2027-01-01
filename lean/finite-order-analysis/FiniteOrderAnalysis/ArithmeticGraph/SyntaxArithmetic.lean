import FiniteOrderAnalysis.Internal.ApertureDiagramPair
import FiniteOrderAnalysis.Internal.ApertureDiagramSegments

/-! Arithmetic operations in the arbitrary Stock numerical quotient,
identified with the literal + and × source constructors. -/
namespace Aperture.Names.Mixed.Numerics
open Z3Source Z3Source.Diagram Bridge Formula
noncomputable section
variable {B : Base}

theorem sourceBinCongr {a a' b b' : NumTm}
    (f : NumTm → NumTm → NumTm)
    (first : ∀ t, Computed 1 (fun xs => f (xs 0) t))
    (second : ∀ t, Computed 1 (fun xs => f t (xs 0)))
    (h : Equal B.table a a') (k : Equal B.table b b') :
    Equal B.table (f a b) (f a' b') := by
  have l := replaceTerm (P := fun z => Equal B.table (f a b) (f z b)) B.enough
    (Defined.eq B.table B.enough (.param _) (first b)) h (Equal.refl B.enough _)
  exact replaceTerm (P := fun z => Equal B.table (f a b) (f a' z)) B.enough
    (Defined.eq B.table B.enough (.param _) (second a')) k l

theorem sourceAddCongr {a a' b b' : NumTm}
    (h : Equal B.table a a') (k : Equal B.table b b') :
    Equal B.table (.add a b) (.add a' b') :=
  sourceBinCongr .add (fun t=>Computed.add (.var 0) (.param t))
    (fun t=>Computed.add (.param t) (.var 0)) h k

theorem sourceMulCongr {a a' b b' : NumTm}
    (h : Equal B.table a a') (k : Equal B.table b b') :
    Equal B.table (.mul a b) (.mul a' b') :=
  sourceBinCongr .mul (fun t=>Computed.mul (.var 0) (.param t))
    (fun t=>Computed.mul (.param t) (.var 0)) h k

def syntaxAdd (x y : Q B) := lit B (.add (raw x) (raw y))
def syntaxMul (x y : Q B) := lit B (.mul (raw x) (raw y))

theorem syntaxAddLit (a b : NumTm) :
    syntaxAdd (lit B a) (lit B b) = lit B (.add a b) :=
  lit_eq.mpr (sourceAddCongr (raw_lit B a) (raw_lit B b))

theorem syntaxMulLit (a b : NumTm) :
    syntaxMul (lit B a) (lit B b) = lit B (.mul a b) :=
  lit_eq.mpr (sourceMulCongr (raw_lit B a) (raw_lit B b))

theorem Atom.mul {Y : Type} {a : Y → Assign.Map} {f g : Y → NumTm}
    (d : Atom a .nat f) (e : Atom a .nat g) :
    Atom a .nat (fun y=> .mul (f y) (g y)) := by
  obtain ⟨x,h⟩ := d.extract
  obtain ⟨z,w⟩ := e.extract
  refine ⟨.num (.mul x z),rfl,fun y=>?_⟩
  simp only [Assign.tm,Assign.num,h,w,termOf]

theorem syntaxAddZero (x : Q B) : syntaxAdd x 0=x := by
  rw [←lit_raw x,←lit_zero B,syntaxAddLit,lit_raw]
  exact (lit_eq.mpr (addZero B.table B.enough (raw x))).trans (lit_raw x)

theorem syntaxAddNext (x y : Q B) : syntaxAdd x (S y) = S (syntaxAdd x y) := by
  rw [←lit_raw x,←lit_raw y,←lit_next,syntaxAddLit,syntaxAddLit,←lit_next]
  exact lit_eq.mpr (addNext B.table B.enough (raw x) (raw y))

theorem syntaxAddExact (x y : Q B) : syntaxAdd x y=x+y := by
  refine inductionQ (P:=fun i=>syntaxAdd x i=x+i) ?_ ?_ ?_ y
  · have h := same (Term.atom (B:=B) (Atom.add ((root.next .nat) .nat (raw x)) (Atom.fresh .nat base)))
      ((Term.fixed (root.next .nat) x).add (Term.here B base))
    refine h.iffOf (fun z=>?_ )
    change lit B (.add (raw x) z.1)=x+lit B z.1 ↔ syntaxAdd x (lit B z.1)=x+lit B z.1
    have e : syntaxAdd x (lit B z.1)=lit B (.add (raw x) z.1) :=
      (congrArg (fun v=>syntaxAdd v (lit B z.1)) (lit_raw x).symm).trans (syntaxAddLit _ _)
    rw [e]
  · rw [syntaxAddZero,add_zero]
  · intro i ih
    rw [syntaxAddNext,add_s,ih]

theorem literalAddExact (a b : NumTm) :
    lit B (.add a b) = lit B a + lit B b :=
  (syntaxAddLit (B:=B) a b).symm.trans (syntaxAddExact _ _)

theorem mulZero (B : Base) : ∀ a : NumTm, Equal B.table (.mul a .zero) .zero := by
  apply pa B.table B.enough .mulZero
  apply Says.everyN
  intro a
  exact .same _

theorem mulNext (B : Base) : ∀ a b : NumTm,
    Equal B.table (.mul a b.succ) (.add (.mul a b) a) := by
  apply pa B.table B.enough .mulSucc
  apply Says.everyN
  intro a
  apply Says.everyN
  intro b
  change Says B.table (.eqN (.mul (slot 0 b (a.lift 0)) b.succ)
    (.add (.mul (slot 0 b (a.lift 0)) b) (slot 0 b (a.lift 0)))) _
  rw [Aperture.Names.strip]
  exact .same _

theorem syntaxMulZero (x : Q B) : syntaxMul x 0=0 := by
  rw [←lit_raw x,←lit_zero B,syntaxMulLit]
  exact lit_eq.mpr (mulZero B (raw x))

theorem syntaxMulNext (x y : Q B) : syntaxMul x (S y)=syntaxMul x y+x := by
  rw [←lit_raw x,←lit_raw y,←lit_next,syntaxMulLit,syntaxMulLit,←literalAddExact]
  exact lit_eq.mpr (mulNext B (raw x) (raw y))

def graphMul : PR 2 := .recN .zero (Code.add (.proj 0) (.proj 2))
instance : Mul (Q B) := ⟨fun a b=>two graphMul b a⟩

@[simp] theorem mul_zero (a : Q B) : a*0=0 := by
  change two graphMul 0 a=0
  rw [two,graphMul,evBase,evZero]

theorem mul_s (a b : Q B) : a*S b = a*b+a := by
  change two graphMul (S b) a=_
  rw [two,graphMul,evStep,evAdd,evProj,evProj]
  rfl

theorem Term.mul {Y : Type} {a : Y → Assign.Map} {f g : Y → Q B}
    (u : Term a f) (v : Term a g) : Term a (fun y=>f y*g y) :=
  Term.two graphMul v u

theorem syntaxMulExact (x y : Q B) : syntaxMul x y=x*y := by
  refine inductionQ (P:=fun i=>syntaxMul x i=x*i) ?_ ?_ ?_ y
  · have h := same (Term.atom (B:=B) (Atom.mul ((root.next .nat) .nat (raw x)) (Atom.fresh .nat base)))
      ((Term.fixed (root.next .nat) x).mul (Term.here B base))
    refine h.iffOf (fun z=>?_ )
    change lit B (.mul (raw x) z.1)=x*lit B z.1 ↔ syntaxMul x (lit B z.1)=x*lit B z.1
    have e : syntaxMul x (lit B z.1)=lit B (.mul (raw x) z.1) :=
      (congrArg (fun v=>syntaxMul v (lit B z.1)) (lit_raw x).symm).trans (syntaxMulLit _ _)
    rw [e]
  · rw [syntaxMulZero,mul_zero]
  · intro i ih
    rw [syntaxMulNext,mul_s,ih]

theorem lit_mul (a b : NumTm) :
    lit B (.mul a b) = lit B a * lit B b :=
  (syntaxMulLit (B:=B) a b).symm.trans (syntaxMulExact _ _)

#print axioms literalAddExact
#print axioms lit_mul
end
end Aperture.Names.Mixed.Numerics
