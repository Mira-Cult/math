import NativeAlgebraLexScope
namespace NativeAlgebraLexScope
noncomputable section
open Classical
set_option maxHeartbeats 500000

def sameLex {A : Type} (O : StairOrder A) : List A→List A→Prop
  | a::as,b::bs=>O.lt a b∨(a=b∧sameLex O as bs)
  | _,_=>False

theorem sameLexIrrefl {A : Type} (O : StairOrder A) (a : List A) : ¬sameLex O a a := by
  induction a with
  | nil=>exact id
  | cons a as ih=>
    intro h
    rcases h with h|⟨_,h⟩
    · exact O.irrefl a h
    · exact ih h

theorem sameLexTrans {A : Type} (O : StairOrder A) (a b c : List A) (ab : sameLex O a b) (bc : sameLex O b c) : sameLex O a c := by
  induction a generalizing b c with
  | nil=>cases ab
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

theorem sameLexTri {A : Type} (O : StairOrder A) (a b : List A) (len : a.length=b.length) :
    sameLex O a b∨a=b∨sameLex O b a := by
  induction a generalizing b with
  | nil=>
    cases b
    · exact Or.inr (Or.inl rfl)
    · simp at len
  | cons a as ih=>
    cases b with
    | nil=>simp at len
    | cons b bs=>
      rcases O.tri a b with lt|rfl|lt
      · exact Or.inl (Or.inl lt)
      · have el : as.length=bs.length:=by simpa using len
        rcases ih bs el with e|rfl|e
        · exact Or.inl (Or.inr ⟨rfl,e⟩)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inr ⟨rfl,e⟩))
      · exact Or.inr (Or.inr (Or.inl lt))

def shortLex {A : Type} (O : StairOrder A) (p q : List A) :=
  p.length<q.length∨(p.length=q.length∧sameLex O p q)

theorem shortLexWF {A : Type} (O : StairOrder A) : WellFounded (shortLex O) := by
  have ac : ∀ n,∀ q : List A,q.length=n→Acc (shortLex O) q := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih=>
      cases n with
      | zero=>
        intro q len
        cases q with
        | nil=>
          apply Acc.intro
          intro p st
          rcases st with h|⟨_,h⟩
          · exact False.elim (Nat.not_lt_zero _ h)
          · cases p <;> cases h
        | cons a as=>simp at len
      | succ n=>
        have headAcc : ∀ a,∀ as : List A,as.length=n→Acc (shortLex O) (a::as) := by
          intro a
          induction a using O.wf.induction with
          | h a ai=>
            intro as len
            have tailAcc := ih n (by omega) as len
            induction tailAcc with
            | intro as _ ti=>
              apply Acc.intro
              intro p st
              have al : (a::as).length=n+1:=by simp [len]
              rcases st with smaller|⟨same,lex⟩
              · exact ih p.length (by omega) p rfl
              · cases p with
                | nil=>simp [al] at same
                | cons b bs=>
                  have bl : bs.length=n:=by simp [al] at same;exact same
                  rcases lex with lt|⟨eq,lt⟩
                  · exact ai b lt bs bl
                  · subst b
                    exact ti bs (Or.inr ⟨bl.trans len.symm,lt⟩) bl
        intro q len
        cases q with
        | nil=>simp at len
        | cons a as=>exact headAcc a as (by simpa using len)
  exact WellFounded.intro (fun q=>ac q.length q rfl)

def shortlexOrder {A : Type} (O : StairOrder A) : StairOrder (List A) where
  zero:=[]
  lt:=shortLex O
  trans:=by
    intro a b c h k
    rcases h with h|⟨e,h⟩
    · rcases k with k|⟨f,k⟩
      · exact Or.inl (Nat.lt_trans h k)
      · exact Or.inl (by omega)
    · rcases k with k|⟨f,k⟩
      · exact Or.inl (by omega)
      · exact Or.inr ⟨e.trans f,sameLexTrans O a b c h k⟩
  irrefl:=fun a h=>h.elim (Nat.lt_irrefl _) (fun k=>sameLexIrrefl O a k.2)
  tri:=by
    intro a b
    rcases Nat.lt_trichotomy a.length b.length with h|h|h
    · exact Or.inl (Or.inl h)
    · rcases sameLexTri O a b h with e|e|e
      · exact Or.inl (Or.inr ⟨h,e⟩)
      · exact Or.inr (Or.inl e)
      · exact Or.inr (Or.inr (Or.inr ⟨h.symm,e⟩))
    · exact Or.inr (Or.inr (Or.inl h))
  zeroLt:=by
    intro a h
    cases a with
    | nil=>exact False.elim (h rfl)
    | cons a as=>exact Or.inl (by simp)
  wf:=shortLexWF O

/-- Scope opening is a distinct active state. It selects an entire
    lower scope (including its immutable data) as the next state. -/
def openLt {A : Type} (O : StairOrder A) : Option A→Option A→Prop
  | some a,some b=>O.lt a b
  | some _,none=>True
  | none,_=>False

theorem openWF {A : Type} (O : StairOrder A) : WellFounded (openLt O) := by
  have ac : ∀ a,Acc (openLt O) (some a) := by
    intro a
    induction a using O.wf.induction with
    | h a ih=>
      apply Acc.intro;intro q st
      cases q with
      | none=>cases st
      | some b=>exact ih b st
  exact WellFounded.intro (fun q=>by
    cases q with
    | some a=>exact ac a
    | none=>apply Acc.intro;intro p st;cases p with
      | none=>cases st
      | some a=>exact ac a)

def openOrder {A : Type} (O : StairOrder A) : StairOrder (Option A) where
  zero:=some O.zero
  lt:=openLt O
  trans:=by
    intro a b c ab bc
    cases a with
    | none=>cases ab
    | some a=>
      cases b with
      | none=>cases c <;> cases bc
      | some b=>
        cases c with
        | none=>exact True.intro
        | some c=>exact O.trans ab bc
  irrefl:=by intro a h;cases a with
    | none=>cases h
    | some a=>exact O.irrefl a h
  tri:=by
    intro a b
    cases a with
    | none=>cases b with
      | none=>exact Or.inr (Or.inl rfl)
      | some b=>exact Or.inr (Or.inr True.intro)
    | some a=>cases b with
      | none=>exact Or.inl True.intro
      | some b=>
        rcases O.tri a b with lt|e|lt
        · exact Or.inl lt
        · exact Or.inr (Or.inl (congrArg some e))
        · exact Or.inr (Or.inr lt)
  zeroLt:=by
    intro a h
    cases a with
    | none=>exact True.intro
    | some a=>exact O.zeroLt a (fun e=>h (congrArg some e))
  wf:=openWF O

#print axioms shortlexOrder
#print axioms openOrder
end
end NativeAlgebraLexScope
