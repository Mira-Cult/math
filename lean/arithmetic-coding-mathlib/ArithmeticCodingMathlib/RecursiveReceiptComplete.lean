import ArithmeticCodingMathlib.RecursiveReceiptSyntax
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Aperture.ComputabilityBridge.RecursiveReceipt
open Aperture.Bridge Aperture.Code

structure ReceiptAt (c n v r : Nat) : Prop where
  valid : unary evalValidPR r=1
  code : codeH r=c
  input : inputH r=n
  value : valueH r=v

def HasReceipt (c n v : Nat) : Prop := ∃ r,ReceiptAt c n v r

theorem ReceiptAt.child {c n v x r : Nat} (h : ReceiptAt c n v x) (hlt : x<r) :
    ChildH r x c n := ⟨hlt,h.valid,h.code,h.input⟩

theorem localAtReceipt (c n v f g a m x y : Nat) :
    LocalRule (receipt c n v f g a m x y) ↔
    let r:=receipt c n v f g a m x y
    let u:=Nat.pair a m=n
    0<r ∧ (
      (c=0 ∧ v=0) ∨
      (c=1 ∧ v=n+1) ∨
      (c=2 ∧ u ∧ v=a) ∨
      (c=3 ∧ u ∧ v=m) ∨
      (c=4*Nat.pair f g+4 ∧ ChildH r x f n ∧ ChildH r y g n ∧ v=Nat.pair (valueH x) (valueH y)) ∨
      (c=4*Nat.pair f g+6 ∧ ChildH r x g n ∧ ChildH r y f (valueH x) ∧ v=valueH y) ∨
      (c=4*Nat.pair f g+5 ∧ u ∧ (
        (m=0 ∧ ChildH r x f a ∧ v=valueH x) ∨
        (0<m ∧ ChildH r x c (Nat.pair a (m-1)) ∧
          ChildH r y g (Nat.pair a (Nat.pair (m-1) (valueH x))) ∧ v=valueH y))) ∨
      (c=4*f+7 ∧ u ∧ ChildH r x f n ∧ (
        (valueH x=0 ∧ v=m) ∨
        (0<valueH x ∧ ChildH r y c (Nat.pair a (m+1)) ∧ v=valueH y)))) := by
  simp [LocalRule,codeH,inputH,valueH,fnH,gnH,aaH,mmH,child₀H,child₁H,fieldReceipt]

theorem mkHasReceipt (c n v f g a m x y : Nat)
    (h : LocalRule (receipt c n v f g a m x y)) : HasReceipt c n v := by
  have h' := fieldReceiptCodes c n v f g a m x y
  exact ⟨_,(evalGuardExact _).mpr h,h'.1,h'.2.1,h'.2.2.1⟩

theorem receiptPositive (c n v f g a m x y : Nat) : 0<receipt c n v f g a m x y := by
  unfold receipt
  omega

theorem hasZero (n : Nat) : HasReceipt 0 n 0 := by
  apply mkHasReceipt 0 n 0 0 0 0 0 0 0
  apply (localAtReceipt _ _ _ _ _ _ _ _ _).mpr
  exact ⟨receiptPositive _ _ _ _ _ _ _ _ _,.inl ⟨rfl,rfl⟩⟩

theorem hasSucc (n : Nat) : HasReceipt 1 n (n+1) := by
  apply mkHasReceipt 1 n (n+1) 0 0 0 0 0 0
  apply (localAtReceipt _ _ _ _ _ _ _ _ _).mpr
  exact ⟨receiptPositive _ _ _ _ _ _ _ _ _,.inr (.inl ⟨rfl,rfl⟩)⟩

theorem hasLeft (a m : Nat) : HasReceipt 2 (Nat.pair a m) a := by
  apply mkHasReceipt 2 (Nat.pair a m) a 0 0 a m 0 0
  apply (localAtReceipt _ _ _ _ _ _ _ _ _).mpr
  exact ⟨receiptPositive _ _ _ _ _ _ _ _ _,.inr (.inr (.inl ⟨rfl,rfl,rfl⟩))⟩

theorem hasRight (a m : Nat) : HasReceipt 3 (Nat.pair a m) m := by
  apply mkHasReceipt 3 (Nat.pair a m) m 0 0 a m 0 0
  apply (localAtReceipt _ _ _ _ _ _ _ _ _).mpr
  exact ⟨receiptPositive _ _ _ _ _ _ _ _ _,.inr (.inr (.inr (.inl ⟨rfl,rfl,rfl⟩)))⟩

theorem hasPair {f g n u v : Nat} (h₁ : HasReceipt f n u) (h₂ : HasReceipt g n v) :
    HasReceipt (4*Nat.pair f g+4) n (Nat.pair u v) := by
  obtain ⟨x,hx⟩ := h₁
  obtain ⟨y,hy⟩ := h₂
  let c:=4*Nat.pair f g+4
  let r:=receipt c n (Nat.pair u v) f g 0 0 x y
  have hlt := childLess c n (Nat.pair u v) f g 0 0 x y
  have ex : ChildH r x f n := hx.child hlt.1
  have ey : ChildH r y g n := hy.child hlt.2
  apply mkHasReceipt c n (Nat.pair u v) f g 0 0 x y
  apply (localAtReceipt _ _ _ _ _ _ _ _ _).mpr
  exact ⟨receiptPositive _ _ _ _ _ _ _ _ _,.inr (.inr (.inr (.inr (.inl ⟨rfl,ex,ey,by rw [hx.value,hy.value]⟩))))⟩

theorem hasComp {f g n u v : Nat} (h₁ : HasReceipt g n u) (h₂ : HasReceipt f u v) :
    HasReceipt (4*Nat.pair f g+6) n v := by
  obtain ⟨x,hx⟩ := h₁
  obtain ⟨y,hy⟩ := h₂
  let c:=4*Nat.pair f g+6
  let r:=receipt c n v f g 0 0 x y
  have hlt := childLess c n v f g 0 0 x y
  have ex : ChildH r x g n := hx.child hlt.1
  have ey : ChildH r y f (valueH x) := by rw [hx.value];exact hy.child hlt.2
  apply mkHasReceipt c n v f g 0 0 x y
  apply (localAtReceipt _ _ _ _ _ _ _ _ _).mpr
  exact ⟨receiptPositive _ _ _ _ _ _ _ _ _,.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl,ex,ey,hy.value.symm⟩)))))⟩

theorem hasPrecZero {f g a v : Nat} (h : HasReceipt f a v) :
    HasReceipt (4*Nat.pair f g+5) (Nat.pair a 0) v := by
  obtain ⟨x,hx⟩ := h
  let c:=4*Nat.pair f g+5
  let n:=Nat.pair a 0
  let r:=receipt c n v f g a 0 x 0
  have ex : ChildH r x f a := hx.child (childLess c n v f g a 0 x 0).1
  apply mkHasReceipt c n v f g a 0 x 0
  apply (localAtReceipt _ _ _ _ _ _ _ _ _).mpr
  exact ⟨receiptPositive _ _ _ _ _ _ _ _ _,.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl,rfl,.inl ⟨rfl,ex,hx.value.symm⟩⟩))))))⟩

theorem hasPrecSucc {f g a m u v : Nat}
    (h₁ : HasReceipt (4*Nat.pair f g+5) (Nat.pair a m) u)
    (h₂ : HasReceipt g (Nat.pair a (Nat.pair m u)) v) :
    HasReceipt (4*Nat.pair f g+5) (Nat.pair a (m+1)) v := by
  obtain ⟨x,hx⟩ := h₁
  obtain ⟨y,hy⟩ := h₂
  let c:=4*Nat.pair f g+5
  let n:=Nat.pair a (m+1)
  let r:=receipt c n v f g a (m+1) x y
  have hlt := childLess c n v f g a (m+1) x y
  have ex : ChildH r x c (Nat.pair a (m+1-1)) := by
    simpa using hx.child hlt.1
  have ey : ChildH r y g (Nat.pair a (Nat.pair (m+1-1) (valueH x))) := by
    simpa [hx.value] using hy.child hlt.2
  apply mkHasReceipt c n v f g a (m+1) x y
  apply (localAtReceipt _ _ _ _ _ _ _ _ _).mpr
  exact ⟨receiptPositive _ _ _ _ _ _ _ _ _,.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl,rfl,.inr ⟨by omega,ex,ey,hy.value.symm⟩⟩))))))⟩

theorem hasFindStop {f a m : Nat} (h : HasReceipt f (Nat.pair a m) 0) :
    HasReceipt (4*f+7) (Nat.pair a m) m := by
  obtain ⟨x,hx⟩ := h
  let c:=4*f+7
  let n:=Nat.pair a m
  let r:=receipt c n m f 0 a m x 0
  have ex : ChildH r x f n := hx.child (childLess c n m f 0 a m x 0).1
  apply mkHasReceipt c n m f 0 a m x 0
  apply (localAtReceipt _ _ _ _ _ _ _ _ _).mpr
  exact ⟨receiptPositive _ _ _ _ _ _ _ _ _,.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨rfl,rfl,ex,.inl ⟨hx.value,rfl⟩⟩))))))⟩

theorem hasFindContinue {f a m u v : Nat}
    (h₁ : HasReceipt f (Nat.pair a m) u) (hu : 0<u)
    (h₂ : HasReceipt (4*f+7) (Nat.pair a (m+1)) v) :
    HasReceipt (4*f+7) (Nat.pair a m) v := by
  obtain ⟨x,hx⟩ := h₁
  obtain ⟨y,hy⟩ := h₂
  let c:=4*f+7
  let n:=Nat.pair a m
  let r:=receipt c n v f 0 a m x y
  have hlt := childLess c n v f 0 a m x y
  have ex : ChildH r x f n := hx.child hlt.1
  have ey : ChildH r y c (Nat.pair a (m+1)) := hy.child hlt.2
  apply mkHasReceipt c n v f 0 a m x y
  apply (localAtReceipt _ _ _ _ _ _ _ _ _).mpr
  exact ⟨receiptPositive _ _ _ _ _ _ _ _ _,.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨rfl,rfl,ex,.inr ⟨by rwa [hx.value],ey,hy.value.symm⟩⟩))))))⟩

open Nat.Partrec.Code Encodable

theorem encodePairIndex (f g : Machine) :
    Encodable.encode (.pair f g : Machine)=4*Nat.pair (Encodable.encode f) (Encodable.encode g)+4 := by
  change 2*(2*Nat.pair (Encodable.encode f) (Encodable.encode g))+4=_
  omega
theorem encodeCompIndex (f g : Machine) :
    Encodable.encode (.comp f g : Machine)=4*Nat.pair (Encodable.encode f) (Encodable.encode g)+6 := by
  change 2*(2*Nat.pair (Encodable.encode f) (Encodable.encode g)+1)+4=_
  omega
theorem encodePrecIndex (f g : Machine) :
    Encodable.encode (.prec f g : Machine)=4*Nat.pair (Encodable.encode f) (Encodable.encode g)+5 := by
  change (2*(2*Nat.pair (Encodable.encode f) (Encodable.encode g))+1)+4=_
  omega
theorem encodeFindIndex (f : Machine) :
    Encodable.encode (.rfind' f : Machine)=4*Encodable.encode f+7 := by
  change (2*(2*Encodable.encode f+1)+1)+4=_
  omega

/-- Completeness for every actual terminating bounded independent
code evaluation. The outer induction is on evaluation fuel; the
inner code induction handles calls at unchanged fuel. Primitive
recursion and minimization recurse at strictly smaller fuel. -/
theorem hasReceiptEvaln (k : Nat) : ∀ (c : Machine) (n v : Nat),
    c.evaln k n=some v → HasReceipt (Encodable.encode c) n v := by
  induction k with
  | zero=>intro c n v h;simp [evaln] at h
  | succ k outer =>
    intro c
    induction c with
    | zero =>
      intro n v h
      have hn : n≤k := Nat.le_of_lt_succ (evaln_bound h)
      simp [evaln,hn] at h
      subst v
      exact hasZero n
    | succ =>
      intro n v h
      have hn : n≤k := Nat.le_of_lt_succ (evaln_bound h)
      simp [evaln,hn] at h
      subst v
      exact hasSucc n
    | left =>
      intro n v h
      have hn : n≤k := Nat.le_of_lt_succ (evaln_bound h)
      simp [evaln,hn] at h
      subst v
      change HasReceipt 2 n n.unpair.1
      simpa using hasLeft n.unpair.1 n.unpair.2
    | right =>
      intro n v h
      have hn : n≤k := Nat.le_of_lt_succ (evaln_bound h)
      simp [evaln,hn] at h
      subst v
      change HasReceipt 3 n n.unpair.2
      simpa using hasRight n.unpair.1 n.unpair.2
    | pair f g ihf ihg =>
      intro n v h
      have hn : n≤k := Nat.le_of_lt_succ (evaln_bound h)
      cases hf : f.evaln (k+1) n with
      | none=>simp [evaln,hn,hf,Seq.seq] at h
      | some a=>
        cases hg : g.evaln (k+1) n with
        | none=>simp [evaln,hn,hf,hg,Seq.seq] at h
        | some b=>
          simp [evaln,hn,hf,hg] at h
          subst v
          rw [encodePairIndex]
          exact hasPair (ihf n a hf) (ihg n b hg)
    | comp f g ihf ihg =>
      intro n v h
      have hn : n≤k := Nat.le_of_lt_succ (evaln_bound h)
      cases hg : g.evaln (k+1) n with
      | none=>simp [evaln,hn,hg] at h
      | some a=>
        have hf : f.evaln (k+1) a=some v := by simpa [evaln,hn,hg] using h
        rw [encodeCompIndex]
        exact hasComp (ihg n a hg) (ihf a v hf)
    | prec f g ihf ihg =>
      intro n v h
      obtain ⟨⟨a,m⟩,rfl⟩ := Nat.pairEquiv.surjective n
      have hn : Nat.pair a m≤k := Nat.le_of_lt_succ (evaln_bound h)
      cases m with
      | zero =>
        have hf : f.evaln (k+1) a=some v := by simpa [evaln,hn,Nat.unpaired] using h
        rw [encodePrecIndex]
        exact hasPrecZero (ihf a v hf)
      | succ m =>
        cases hp : (Nat.Partrec.Code.prec f g).evaln k (Nat.pair a m) with
        | none=>simp [evaln,hn,Nat.unpaired,hp] at h
        | some u =>
          have hg : g.evaln (k+1) (Nat.pair a (Nat.pair m u))=some v := by
            simpa [evaln,hn,Nat.unpaired,hp] using h
          rw [encodePrecIndex]
          have hp' := outer (.prec f g) (Nat.pair a m) u hp
          rw [encodePrecIndex] at hp'
          exact hasPrecSucc hp' (ihg _ _ hg)
    | rfind' f ihf =>
      intro n v h
      obtain ⟨⟨a,m⟩,rfl⟩ := Nat.pairEquiv.surjective n
      have hn : Nat.pair a m≤k := Nat.le_of_lt_succ (evaln_bound h)
      cases hf : f.evaln (k+1) (Nat.pair a m) with
      | none=>simp [evaln,hn,Nat.unpaired,hf] at h
      | some u=>
        cases u with
        | zero=>
          simp [evaln,hn,Nat.unpaired,hf] at h
          subst v
          rw [encodeFindIndex]
          exact hasFindStop (ihf _ _ hf)
        | succ u=>
          have hr : (Nat.Partrec.Code.rfind' f).evaln k (Nat.pair a (m+1))=some v := by
            simpa [evaln,hn,Nat.unpaired,hf] using h
          have hr' := outer (.rfind' f) (Nat.pair a (m+1)) v hr
          rw [encodeFindIndex] at hr' ⊢
          exact hasFindContinue (ihf _ _ hf) (by omega) hr'

theorem hasReceiptEval {c : Machine} {n v : Nat} (h : v∈c.eval n) :
    HasReceipt (Encodable.encode c) n v := by
  obtain ⟨k,hk⟩ := evaln_complete.mp h
  exact hasReceiptEvaln k c n v hk

#print axioms hasReceiptEvaln
#print axioms hasReceiptEval
#print axioms hasPair
#print axioms hasComp
#print axioms hasPrecSucc
#print axioms hasFindContinue
end Aperture.ComputabilityBridge.RecursiveReceipt
