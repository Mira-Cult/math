import NativeAlgebraLexScope
namespace NativeAlgebraLexScope
noncomputable section
open Classical
set_option maxHeartbeats 600000
set_option maxRecDepth 100000

/-- Finite ordered scope words. The admission test uses the
    previous-level operation-derived order, not ordinal annotations. -/
def descending {A : Type} (O : StairOrder A) : List A→Prop
  | []=>True
  | [_]=>True
  | a::b::xs=>(O.lt b a∨b=a)∧descending O (b::xs)

def wordLex {A : Type} (O : StairOrder A) : List A→List A→Prop
  | [],_::_=>True
  | a::as,b::bs=>O.lt a b∨(a=b∧wordLex O as bs)
  | _,_=>False

theorem wordLexIrrefl {A : Type} (O : StairOrder A) (a : List A) : ¬wordLex O a a := by
  induction a with
  | nil=>exact id
  | cons a as ih=>intro h;exact h.elim (O.irrefl a) (fun h=>ih h.2)

theorem wordLexTrans {A : Type} (O : StairOrder A) (a b c : List A)
    (ab : wordLex O a b) (bc : wordLex O b c) : wordLex O a c := by
  induction a generalizing b c with
  | nil=>cases c with
    | nil=>cases b <;> cases bc
    | cons c cs=>exact True.intro
  | cons a as ih=>
    cases b with
    | nil=>cases ab
    | cons b bs=>
      cases c with
      | nil=>cases bc
      | cons c cs=>
        rcases ab with h|⟨e,h⟩
        · rcases bc with k|⟨f,_⟩
          · exact Or.inl (O.trans h k)
          · subst c;exact Or.inl h
        · rcases bc with k|⟨f,k⟩
          · subst b;exact Or.inl k
          · exact Or.inr ⟨e.trans f,ih bs cs h k⟩

theorem wordLexTri {A : Type} (O : StairOrder A) (a b : List A) :
    wordLex O a b∨a=b∨wordLex O b a := by
  induction a generalizing b with
  | nil=>cases b with
    | nil=>exact Or.inr (Or.inl rfl)
    | cons b bs=>exact Or.inl True.intro
  | cons a as ih=>
    cases b with
    | nil=>exact Or.inr (Or.inr True.intro)
    | cons b bs=>
      rcases O.tri a b with lt|rfl|lt
      · exact Or.inl (Or.inl lt)
      · rcases ih bs with e|rfl|e
        · exact Or.inl (Or.inr ⟨rfl,e⟩)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inr ⟨rfl,e⟩))
      · exact Or.inr (Or.inr (Or.inl lt))

theorem descTail {A : Type} {O : StairOrder A} {a : A} {xs : List A}
    (h : descending O (a::xs)) : descending O xs := by
  cases xs with
  | nil=>exact True.intro
  | cons b bs=>exact h.2

def CNFScope {A : Type} (O : StairOrder A) := {xs : List A // descending O xs}
def cnfLt {A : Type} (O : StairOrder A) (p q : CNFScope O) := wordLex O p.val q.val

def cnfNil {A : Type} (O : StairOrder A) : CNFScope O := ⟨[],True.intro⟩

theorem cnfNilAcc {A : Type} (O : StairOrder A) : Acc (cnfLt O) (cnfNil O) :=
  Acc.intro _ (fun p h=>False.elim (by rcases p with ⟨xs,_⟩;cases xs <;> cases h))

theorem cnfHeadAcc {A : Type} (O : StairOrder A) (a : A)
    (outer : ∀ b,O.lt b a→∀ xs (h : descending O (b::xs)),Acc (cnfLt O) ⟨b::xs,h⟩) :
    ∀ (tail : CNFScope O),Acc (cnfLt O) tail→∀ (h : descending O (a::tail.val)),Acc (cnfLt O) ⟨a::tail.val,h⟩ := by
  intro t acc
  induction acc with
  | intro t _ ih=>
    intro h
    apply Acc.intro
    intro p lt
    rcases p with ⟨xs,hxs⟩
    cases xs with
    | nil=>exact cnfNilAcc O
    | cons b bs=>
      rcases lt with less|⟨eq,tailLt⟩
      · exact outer b less bs hxs
      · subst b
        let bt : CNFScope O := ⟨bs,descTail hxs⟩
        have s : cnfLt O bt t := tailLt
        exact ih bt s hxs

theorem cnfWF {A : Type} (O : StairOrder A) : WellFounded (cnfLt O) := by
  have headAcc : ∀ a,∀ xs (h : descending O (a::xs)),Acc (cnfLt O) ⟨a::xs,h⟩ := by
    intro a
    induction a using O.wf.induction with
    | h a outer=>
      have go : ∀ n,∀ xs (h : descending O (a::xs)),xs.length=n→Acc (cnfLt O) ⟨a::xs,h⟩ := by
        intro n
        induction n using Nat.strongRecOn with
        | ind n ih=>
          intro xs h len
          let t : CNFScope O := ⟨xs,descTail h⟩
          have atail : Acc (cnfLt O) t := by
            cases xs with
            | nil=>exact cnfNilAcc O
            | cons b bs=>
              have d : (O.lt b a∨b=a) ∧ descending O (b::bs):=h
              rcases d.1 with lt|eq
              · exact outer b lt bs d.2
              · subst b
                have smaller : bs.length<n:=by simp at len;omega
                exact ih bs.length smaller bs d.2 rfl
          exact cnfHeadAcc O a outer t atail h
      intro xs h
      exact go xs.length xs h rfl
  exact WellFounded.intro (fun q=>by
    rcases q with ⟨xs,h⟩
    cases xs with
    | nil=>exact cnfNilAcc O
    | cons a as=>exact headAcc a as h)

def cnfOrder {A : Type} (O : StairOrder A) : StairOrder (CNFScope O) where
  zero:=cnfNil O
  lt:=cnfLt O
  trans:=fun h k=>wordLexTrans O _ _ _ h k
  irrefl:=fun a=>wordLexIrrefl O a.val
  tri:=by
    intro a b
    rcases wordLexTri O a.val b.val with h|e|h
    · exact Or.inl h
    · exact Or.inr (Or.inl (Subtype.ext e))
    · exact Or.inr (Or.inr h)
  zeroLt:=by
    intro a h
    rcases a with ⟨xs,hxs⟩
    cases xs with
    | nil=>exact False.elim (h rfl)
    | cons a as=>exact True.intro
  wf:=cnfWF O

/-- One uniform recursively generated closure over an arbitrary
    previous row algebra. No set-of-all-subsets operation. -/
def IterBundle {A : Type} (O : StairOrder A) : Nat→Σ X : Type,StairOrder X
  | 0=>⟨A,O⟩
  | n+1=>let B:=IterBundle O n;⟨CNFScope B.2,cnfOrder B.2⟩
#print axioms cnfWF
#print axioms cnfOrder
end
end NativeAlgebraLexScope
