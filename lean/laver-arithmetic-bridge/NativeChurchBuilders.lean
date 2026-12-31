import NativeTypeWeakening

namespace NativeQuery.NativeChurchBuilders
open NativeLongAsk.FinitePlan.Numeric
open NativeLongAsk (Term Ty CN levelKind)
open NativeLongAsk.Ty
open NativeQuery.NativeTypedBuilders NativeQuery.NativeTypeWeakening
open NativeQuery.AddressedTypeTranslation

variable {g : Nat} {κ : List Nat} {Γ : List Ty} {a b : Ty}

def X : Ty := .var 0
def fX : Ty := .arr X X

theorem xKind (g : Nat) (κ : List Nat) :
    RawLongTy (g+2) (context g (0::κ)) X 0 :=
  .var rfl (kindAdmitted _ 0 (Nat.zero_le _))

def iterBody (g : Nat) (κ : List Nat) (Γ : List Ty) : Nat → Tm g (0::κ) (X::fX::Γ) X
  | 0 => Tm.var 0 rfl
  | n+1 => Tm.app (Tm.var 1 rfl) (iterBody g κ Γ n)

def numeral (n : Nat) : Tm g κ Γ CN :=
  Tm.gen 0 (Nat.zero_le g) (Tm.lam (.arr (xKind g κ) (xKind g κ)) (Tm.lam (xKind g κ)
    (iterBody g κ (Γ.map (fun a : Ty => a.ren (·+1))) n)))

def iterate (n : Tm g κ Γ CN) (ha : RawLongTy (g+2) (context g κ) a 0)
    (f : Tm g κ Γ (.arr a a)) (x : Tm g κ Γ a) : Tm g κ Γ a :=
  Tm.app (Tm.app (Tm.spec 0 n a ha) f) x

def succNum (n : Tm g κ Γ CN) : Tm g κ Γ CN :=
  Tm.gen 0 (Nat.zero_le g) (Tm.lam (.arr (xKind g κ) (xKind g κ)) (Tm.lam (xKind g κ)
    (Tm.app (Tm.var 1 rfl)
      (iterate (((weakenType n 0).weak fX).weak X) (xKind g κ)
        (Tm.var 1 rfl) (Tm.var 0 rfl)))))

def PairType (a b : Ty) : Ty :=
  .all .star (.arr (.arr (a.ren (·+1)) (.arr (b.ren (·+1)) X)) X)

theorem kindWeak {a : Ty} (h : RawLongTy (g+2) (context g κ) a 0) :
    RawLongTy (g+2) (context g (0::κ)) (a.ren (·+1)) 0 :=
  kindRename h _ _ (by intro i; rfl)

theorem pairKind (ha : RawLongTy (g+2) (context g κ) a 0)
    (hb : RawLongTy (g+2) (context g κ) b 0) :
    RawLongTy (g+2) (context g κ) (PairType a b) 0 := by
  apply RawLongTy.all (kindAdmitted _ 0 (Nat.zero_le _))
  rw [←contextCons]
  exact .arr (.arr (kindWeak ha) (.arr (kindWeak hb) (xKind _ _))) (xKind _ _)

def mkPair (x : Tm g κ Γ a) (y : Tm g κ Γ b)
    (ha : RawLongTy (g+2) (context g κ) a 0) (hb : RawLongTy (g+2) (context g κ) b 0) :
    Tm g κ Γ (PairType a b) :=
  Tm.gen 0 (Nat.zero_le g)
    (Tm.lam (.arr (kindWeak ha) (.arr (kindWeak hb) (xKind g κ)))
      (Tm.app (Tm.app (Tm.var 0 rfl) ((weakenType x 0).weak _)) ((weakenType y 0).weak _)))

theorem pairPlug (a b c : Ty) :
    (Ty.arr (.arr (a.ren (·+1)) (.arr (b.ren (·+1)) X)) X).plug c =
      .arr (.arr a (.arr b c)) c := by
  change Ty.arr (Ty.arr ((a.ren (·+1)).plug c) (Ty.arr ((b.ren (·+1)).plug c) c)) c = _
  rw [plug_lift,plug_lift]

def fst (p : Tm g κ Γ (PairType a b))
    (ha : RawLongTy (g+2) (context g κ) a 0) (hb : RawLongTy (g+2) (context g κ) b 0) :
    Tm g κ Γ a := by
  have x := Tm.spec 0 p a ha
  change Tm g κ Γ ((Ty.arr (.arr (a.ren (·+1)) (.arr (b.ren (·+1)) X)) X).plug a) at x
  rw [pairPlug] at x
  exact Tm.app x (Tm.lam ha (Tm.lam hb (Tm.var 1 rfl)))

def snd (p : Tm g κ Γ (PairType a b))
    (ha : RawLongTy (g+2) (context g κ) a 0) (hb : RawLongTy (g+2) (context g κ) b 0) :
    Tm g κ Γ b := by
  have x := Tm.spec 0 p b hb
  change Tm g κ Γ ((Ty.arr (.arr (a.ren (·+1)) (.arr (b.ren (·+1)) X)) X).plug b) at x
  rw [pairPlug] at x
  exact Tm.app x (Tm.lam ha (Tm.lam hb (Tm.var 0 rfl)))

/-- Paper (I): the actual Church iteration of the suspended
computation, with all state effects remaining behind lambda binders. -/
def recN (z : Tm g κ Γ a) (h : Tm g κ Γ (.arr CN (M (.arr a (M a)))))
    (n : Tm g κ Γ CN) (ha : RawLongTy (g+2) (context g κ) a 0) :
    Tm g κ Γ (M a) := by
  let P := PairType CN (M a)
  have hP : RawLongTy (g+2) (context g κ) P 0 := pairKind (cnKind _ _) (mKind ha)
  have p : Tm g κ (P::Γ) P := Tm.var 0 rfl
  let ix := fst p (cnKind _ _) (mKind ha)
  let m := snd p (cnKind _ _) (mKind ha)
  let succPair : Tm g κ (P::Γ) P :=
    mkPair (succNum ix)
      (bind m (Tm.lam ha
        (bind (Tm.app ((h.weak P).weak a) (ix.weak a))
          (Tm.lam (.arr ha (mKind ha)) (Tm.app (Tm.var 0 rfl) (Tm.var 1 rfl)))
          (.arr ha (mKind ha)) ha)) ha ha)
      (cnKind _ _) (mKind ha)
  exact snd (iterate n hP (Tm.lam hP succPair)
    (mkPair (numeral 0) (eta z ha) (cnKind _ _) (mKind ha)))
    (cnKind _ _) (mKind ha)

#print axioms numeral
#print axioms succNum
#print axioms mkPair
#print axioms fst
#print axioms snd
#print axioms recN
end NativeQuery.NativeChurchBuilders
