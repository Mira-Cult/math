import GradedClocks.Internal.ApertureOracle

namespace Aperture.Pure.Oracle
open Online
open Syntax (Proper Argument normalize)

def K (a : Proper) := Proper.arr a Next
def M (a : Proper) := Proper.arr N (.arr (K a) Online.I)

-- Ground in the witness calculus is the primitive numerical type.
def Ty : Proper → Proper
  | .ground => N
  | .var i => .var i
  | .app f v => .app f (Ty v)
  | .arr a b => .arr (Ty a) (M (Ty b))
  | .all op u => .all op (Ty u)

def arg : Argument → Argument
  | .proper u => .proper (Ty u)
  | .lambda u => .lambda (Ty u)
  | .bare f => .bare f

theorem weakN (p o c d) : Syntax.weaken p o c d N = N := by
  simp [N,Syntax.weaken,Syntax.shift]

theorem insertN (a p o) : Syntax.insert a p o N = N := by
  simp [N,Syntax.insert,Syntax.lower]

theorem instN (a p o) : Syntax.instantiate a p o N = N := by
  simp [N,Syntax.instantiate]

theorem tyWeak (p o c d : Nat) (u : Proper) :
    Ty (Syntax.weaken p o c d u) = Syntax.weaken p o c d (Ty u) := by
  induction u generalizing c d with
  | all b u ih => cases b <;> simp [Ty,Syntax.weaken,ih]
  | _ => simp_all [Ty,M,K,Next,Online.I,weakN,Syntax.weaken]

theorem tyInsert (x : Proper) (p o : Nat) (u : Proper) :
    Ty (Syntax.insert x p o u) = Syntax.insert (Ty x) p o (Ty u) := by
  induction u generalizing p o with
  | all b u ih => cases b <;> simp [Ty,Syntax.insert,ih]
  | var i => by_cases e : p = i <;> simp [Ty,Syntax.insert,e,tyWeak]
  | _ => simp_all [Ty,M,K,Next,Online.I,insertN,Syntax.insert]

theorem tyInst (x : Proper) (p o : Nat) (u : Proper) :
    Ty (Syntax.instantiate x p o u) = Syntax.instantiate (Ty x) p o (Ty u) := by
  induction u generalizing p o with
  | all b u ih => cases b <;> simp [Ty,Syntax.instantiate,ih]
  | app f v ih => by_cases e : o = f <;> simp [Ty,Syntax.instantiate,e,tyWeak,tyInsert,ih]
  | _ => simp_all [Ty,M,K,Next,Online.I,instN,Syntax.instantiate]

theorem tyNorm (x : Argument) (u : Proper) :
    Ty (normalize x u) = normalize (arg x) (Ty u) := by
  cases x with
  | proper a => exact tyInsert a 0 0 u
  | lambda a => exact tyInst a 0 0 u
  | bare f => exact tyInst (.app f (.var 0)) 0 0 u

theorem noShift (u : Proper) (c d : Nat) : Syntax.weaken 0 0 c d u = u := by
  induction u generalizing c d with
  | all b u ih => cases b <;> simp [Syntax.weaken,ih]
  | _ => simp_all [Syntax.weaken,Syntax.shift]

variable {Γ : List Proper} {a b : Proper} {m f : S}

def returnTyped (d : CBV Γ m a) : CBV Γ (.app pureK m) (M a) :=
  .app (a := a) (.lam (.lam (.lam
    (.app (a := N) (.app (a := a) (.var rfl) (.var rfl)) (.var rfl))))) d

def seqTyped (d : CBV Γ m (M a)) (g : CBV Γ f (.arr a (M b))) : CBV Γ (seq m f) (M b) :=
  .app (a := .arr a (M b)) (.app (a := M a)
    (.lam (.lam (.lam (.lam
      (.app (a := K a) (.app (a := N) (.var rfl) (.var rfl))
        (.lam (.lam (.app (a := K b) (.app (a := N)
          (.app (a := a) (.var rfl) (.var rfl)) (.var rfl)) (.var rfl))))))))) d) g

def Step (a : Proper) := Proper.arr N (M (.arr a (M a)))
def Select (a : Proper) := Proper.arr N (.arr (M a) (M a))
def Pack (a : Proper) := Proper.arr (Select a) (M a)

def advanceTyped (Γ : List Proper) (a : Proper) :
    CBV (M a::N::Select a::Pack a::N::Step a::Γ) advance (.arr a (M a)) :=
  .lam (seqTyped (a := .arr a (M a)) (.app (a := N) (.var rfl) (.var rfl))
    (.lam (.app (a := a) (.var rfl) (.var rfl))))

def stepTyped (Γ : List Proper) (a : Proper) :
    CBV (N::Step a::Γ) stepK (.arr (Pack a) (Pack a)) :=
  .lam (.lam (.app (a := Select a) (.var rfl) (.lam (.lam
    (.app (a := M a) (.app (a := N) (.var rfl)
      (.app (a := N) (succTyped _) (.var rfl)))
      (seqTyped (.var rfl) (advanceTyped Γ a)))))))

def pairTyped (Γ : List Proper) (a : Proper) :
    CBV Γ pairK (.arr N (.arr (M a) (Pack a))) :=
  .lam (.lam (.lam (.app (a := M a) (.app (a := N) (.var rfl) (.var rfl)) (.var rfl))))

def specializeNum (d : CBV Γ m N) (a : Proper) :
    CBV Γ m (.arr (.arr a a) (.arr a a)) := by
  have h := atType a d
  simp only [normalize,Syntax.Argument.operator,Syntax.Argument.body,Syntax.insert,
    Bool.false_eq_true,↓reduceIte,noShift] at h
  exact h

def recTyped (Γ : List Proper) (a : Proper) :
    CBV Γ recK (.arr a (.arr (Step a) (.arr N (M a)))) :=
  .lam (.lam (.lam (.app (a := Select a)
    (.app (a := Pack a) (.app (a := .arr (Pack a) (Pack a))
      (specializeNum (.var rfl) (Pack a)) (stepTyped _ a))
      (.app (a := M a) (.app (a := N) (pairTyped _ a) (zeroTyped _)) (returnTyped (.var rfl))))
    (.lam (.lam (.var rfl))))))

end Aperture.Pure.Oracle
