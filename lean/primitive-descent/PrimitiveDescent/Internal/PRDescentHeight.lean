import PrimitiveDescent.Internal.PRDescentInterp

/-! Written depths depend on sort and formula shape, not valuations,
    numeric terms, forwarded handles, or frozen operands. -/
namespace Aperture.Graded.PrimitiveDescent.Syntax
open Types Z3Source

@[simp] theorem hTop : height .top = 0 := rfl
@[simp] theorem hBot : height .bot = 0 := rfl
@[simp] theorem hTag (c i x y) : height (.tag c i x y) = 0 := rfl
@[simp] theorem hArr (a b) : height (arr a b) = max (height a) (height b)+1 := rfl
@[simp] theorem hDep (a b) : height (dep a b) = max (height (a 0)) (height (b 0))+1 := rfl
@[simp] theorem hAll (b) : height (all b) = height (b (.point 0)) + 1 := rfl
@[simp] theorem hNot (a) : height (notV a) = height a+1 := by simp [notV]
@[simp] theorem hJ (a) : height (J a) = height a+2 := by simp [J]
@[simp] theorem hConj (a b) :
    height (conj a b) = max (height a) (height b+1)+2 := by simp [conj]
@[simp] theorem hDisj (a b) :
    height (disj a b) = max (height a+1) (height b+2)+1 := by simp [disj]
@[simp] theorem hIff (a b) :
    height (iffV a b) = max (height a) (height b)+4 := by
  simp only [iffV,hConj,hArr]
  omega

@[simp] theorem hN (n) : height (numeral n) = 3 := rfl
@[simp] theorem hPr (a b) :
    height (product a b) = max (height a) (height b+1)+3 := by simp [product,test]

def qH : SortTy → Nat → Nat
  | .nat, h => max 3 h+1
  | .set _, h => h+1

def mH : SortTy → Nat
  | .nat => 2
  | .set t => max (qH t (mH t+4)) 2+2
def eH : SortTy → Nat
  | .nat => 2
  | .set t => qH t (mH t+4)

theorem hQuant {s : SortTy} {a : Obj → V} {i : Nat} (h : ∀ x, height (a x) = i) :
    height (quant s a) = qH s i := by
  cases s <;> simp [quant,qH,h]

@[simp] theorem hMem (s : SortTy) (x f : Obj) : height (mem s x f) = mH s := by
  induction s generalizing x f with
  | nat => rfl
  | set t ih =>
    rw [mem,hAll,hArr,hJ,hTag]
    have q (u v : Obj) : height (quant t (fun a => iffV (mem t a u) (mem t a v))) =
        qH t (mH t+4) := hQuant (fun _ => by simp [ih])
    simp [q,mH]

@[simp] theorem hEq (s : SortTy) (x y : Obj) : height (equal s x y) = eH s := by
  cases s with
  | nat => rw [equal,hJ]; split <;> rfl
  | set t => rw [equal,eH]; exact hQuant (fun _ => by simp)

def depth : Fm → Nat
  | .bot => 0
  | .eq s _ _ => eH s
  | .mem s _ _ => mH s
  | .neg a => depth a+1
  | .imp a b => max (depth a) (depth b)+1
  | .and a b => max (depth a) (depth b+1)+2
  | .or a b => max (depth a+1) (depth b+2)+1
  | .all s a => qH s (depth a)
  | .ex s a => qH s (depth a+1)+1

@[simp] theorem hInterp (e : Scope) (a : Fm) : height (interp e a) = depth a := by
  induction a generalizing e with
  | all s a ih => rw [interp,depth]; exact hQuant (fun _ => ih _)
  | ex s a ih => rw [interp,depth,hNot]; congr 1; exact hQuant (fun _ => by simp [ih])
  | _ => simp_all [interp,depth]

@[simp] theorem hLift (s : SortTy) (i : Nat) (a : Fm) :
    depth (a.lift s i) = depth a := by
  induction a generalizing i <;> simp_all [Fm.lift,depth]

@[simp] theorem hSubst (s : SortTy) (i : Nat) (w : Tm) (a : Fm) :
    depth (a.subst s i w) = depth a := by
  induction a generalizing i w <;> simp_all [Fm.subst,depth]

@[simp] theorem hPacket (e : Scope) (a : Fm) (i : Nat) :
    height (packet e a i) = max 3 (depth a+1)+3 := by simp [packet]

#print axioms hInterp
#print axioms hSubst
end Aperture.Graded.PrimitiveDescent.Syntax
