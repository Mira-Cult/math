import NativeAlgebraCNFScope
namespace NativeAlgebraLexScope
noncomputable section
open Classical
set_option maxHeartbeats 600000

/-- The prior-level binary operation and its terminal label
    suffice to compute its strict comparison. -/
def detected {A : Type} (m : A→A→A) (zero p q : A) := q≠zero ∧ m q p=p

theorem detectedExact {A : Type} (O : StairOrder A) (p q : A) :
    detected (op O) O.zero p q↔O.lt p q := by
  constructor
  · rintro ⟨hq,e⟩
    unfold op at e
    split at e
    · rename_i h;exact h.elim (fun z=>False.elim (hq z)) id
    · exact e ▸ O.zeroLt q hq
  · intro h
    exact ⟨fun e=>notLtZero O p (e ▸ h),by simp [op,h]⟩

def detectDescending {A : Type} (m : A→A→A) (zero : A) : List A→Prop
  | []=>True
  | [_]=>True
  | a::b::xs=>(detected m zero b a∨b=a)∧detectDescending m zero (b::xs)

def detectLex {A : Type} (m : A→A→A) (zero : A) : List A→List A→Prop
  | [],_::_=>True
  | a::as,b::bs=>detected m zero a b∨(a=b∧detectLex m zero as bs)
  | _,_=>False

theorem detectDescendingExact {A : Type} (O : StairOrder A) (xs : List A) :
    detectDescending (op O) O.zero xs↔descending O xs := by
  induction xs with
  | nil=>exact Iff.rfl
  | cons a xs ih=>
    cases xs with
    | nil=>exact Iff.rfl
    | cons b bs=>
      change ((detected (op O) O.zero b a∨b=a)∧detectDescending (op O) O.zero (b::bs))↔
        ((O.lt b a∨b=a)∧descending O (b::bs))
      rw [detectedExact,ih]

theorem detectLexExact {A : Type} (O : StairOrder A) (a b : List A) :
    detectLex (op O) O.zero a b↔wordLex O a b := by
  induction a generalizing b with
  | nil=>cases b <;> exact Iff.rfl
  | cons a as ih=>
    cases b with
    | nil=>exact Iff.rfl
    | cons b bs=>
      change (detected (op O) O.zero a b∨(a=b∧detectLex (op O) O.zero as bs))↔
        (O.lt a b∨(a=b∧wordLex O as bs))
      rw [detectedExact,ih]

/-- The actual finite source word carrier can be generated using
    just the previous algebra's terminal and one operation. -/
def DetectedScope {A : Type} (m : A→A→A) (zero : A) := {xs : List A // detectDescending m zero xs}

def detectedZero {A : Type} (m : A→A→A) (z : A) : DetectedScope m z := ⟨[],True.intro⟩
def detectedMul {A : Type} (m : A→A→A) (z : A) (q s : DetectedScope m z) : DetectedScope m z :=
  if q=detectedZero m z∨detectLex m z s.val q.val then s else detectedZero m z

def toCNF {A : Type} (O : StairOrder A) (q : DetectedScope (op O) O.zero) : CNFScope O :=
  ⟨q.val,(detectDescendingExact O q.val).mp q.property⟩
def fromCNF {A : Type} (O : StairOrder A) (q : CNFScope O) : DetectedScope (op O) O.zero :=
  ⟨q.val,(detectDescendingExact O q.val).mpr q.property⟩

theorem toCNFInj {A : Type} (O : StairOrder A) : Function.Injective (toCNF O) := fun _ _ e=>Subtype.ext (congrArg (fun p : CNFScope O=>p.val) e)
theorem toCNFSurj {A : Type} (O : StairOrder A) : Function.Surjective (toCNF O) := fun q=>⟨fromCNF O q,rfl⟩
theorem toCNFZero {A : Type} (O : StairOrder A) : toCNF O (detectedZero (op O) O.zero)=cnfNil O:=rfl

theorem detectedMulExact {A : Type} (O : StairOrder A) (q s : DetectedScope (op O) O.zero) :
    toCNF O (detectedMul (op O) O.zero q s)=op (cnfOrder O) (toCNF O q) (toCNF O s) := by
  unfold detectedMul op
  have h : q=detectedZero (op O) O.zero↔toCNF O q=cnfNil O :=
    ⟨fun e=>congrArg (toCNF O) e,fun e=>toCNFInj O e⟩
  change toCNF O (if q=detectedZero (op O) O.zero∨detectLex (op O) O.zero s.val q.val then s else detectedZero (op O) O.zero) =
    (if toCNF O q=cnfNil O∨wordLex O s.val q.val then toCNF O s else cnfNil O)
  rw [h,detectLexExact]
  split <;> rfl

/-- Uniform algebraic closure on the actual generated carriers. -/
structure ProductAlgebra (A : Type) where
  zero : A
  mul : A→A→A

def CloseBundle : (Σ A : Type,ProductAlgebra A)→Σ A : Type,ProductAlgebra A
  | ⟨_A,P⟩=>⟨DetectedScope P.mul P.zero,⟨detectedZero P.mul P.zero,detectedMul P.mul P.zero⟩⟩

def RunBundle (P : Σ A : Type,ProductAlgebra A) : Nat→Σ A : Type,ProductAlgebra A
  | 0=>P
  | n+1=>CloseBundle (RunBundle P n)

structure Interp {A : Type} (P : ProductAlgebra A) (O : StairOrder A) : Prop where
  zero : P.zero=O.zero
  exact : P.mul=op O

theorem closeInterp {A : Type} (O : StairOrder A) :
    ∃ (Q : StairOrder (DetectedScope (op O) O.zero)), Q.zero=detectedZero (op O) O.zero ∧
      op Q=detectedMul (op O) O.zero := by
  let f:=toCNF O
  let Q : StairOrder (DetectedScope (op O) O.zero) :=
    { zero:=detectedZero (op O) O.zero
      lt:=fun p q=>cnfLt O (f p) (f q)
      trans:=fun h k=>(cnfOrder O).trans h k
      irrefl:=fun p=>(cnfOrder O).irrefl (f p)
      tri:=by
        intro p q
        rcases (cnfOrder O).tri (f p) (f q) with lt|eq|lt
        · exact Or.inl lt
        · exact Or.inr (Or.inl (toCNFInj O eq))
        · exact Or.inr (Or.inr lt)
      zeroLt:=by
        intro q ne
        exact (cnfOrder O).zeroLt _ (fun e=>ne (toCNFInj O e))
      wf:=InvImage.wf f (cnfOrder O).wf }
  refine ⟨Q,rfl,?_⟩
  funext q s
  apply toCNFInj O
  rw [detectedMulExact]
  unfold op
  have e : q=Q.zero↔f q=(cnfOrder O).zero:=⟨fun e=>congrArg f e,fun e=>toCNFInj O e⟩
  change f (if q=Q.zero∨cnfLt O (f s) (f q) then s else Q.zero) =
    (if f q=(cnfOrder O).zero∨cnfLt O (f s) (f q) then f s else (cnfOrder O).zero)
  rw [e]
  split <;> rfl

theorem closeOrder {A : Type} (P : ProductAlgebra A) (O : StairOrder A) (h : Interp P O) :
    ∃ Q : StairOrder (DetectedScope P.mul P.zero),
      Interp ⟨detectedZero P.mul P.zero,detectedMul P.mul P.zero⟩ Q := by
  rcases P with ⟨z,m⟩
  obtain ⟨hz,hm⟩:=h
  change z=O.zero at hz
  change m=op O at hm
  subst z;subst m
  obtain ⟨Q,qz,qm⟩:=closeInterp O
  exact ⟨Q,qz.symm,qm.symm⟩

theorem runOrder (P : Σ A : Type,ProductAlgebra A) (h : ∃ O : StairOrder P.1,Interp P.2 O) (n : Nat) :
    ∃ O : StairOrder (RunBundle P n).1,Interp (RunBundle P n).2 O := by
  induction n with
  | zero=>exact h
  | succ n ih=>
    obtain ⟨O,hi⟩:=ih
    exact closeOrder (RunBundle P n).2 O hi

#print axioms detectedMulExact
#print axioms runOrder
end
end NativeAlgebraLexScope
