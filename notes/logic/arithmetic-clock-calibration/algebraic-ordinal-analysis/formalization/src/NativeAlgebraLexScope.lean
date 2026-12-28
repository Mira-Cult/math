import NativeOrdinaryCoherentStair
import NativeRankFaithfulProductMap
namespace NativeAlgebraLexScope
open NativeOrdinaryPeriod
noncomputable section
open Classical
set_option maxHeartbeats 500000

/-- Order facts derived from a native powered row test. The order
    is not part of the runtime label: all state labels are row values
    (or their lexicographic products). -/
structure StairOrder (A : Type) where
  zero : A
  lt : A→A→Prop
  trans : ∀ {a b c},lt a b→lt b c→lt a c
  irrefl : ∀ a,¬lt a a
  tri : ∀ a b,lt a b∨a=b∨lt b a
  zeroLt : ∀ a,a≠zero→lt zero a
  wf : WellFounded lt

def op {A : Type} (O : StairOrder A) (q s : A) := if q=O.zero ∨ O.lt s q then s else O.zero

theorem opLeft {A : Type} (O : StairOrder A) (s : A) : op O O.zero s=s := by simp [op]
theorem opRight {A : Type} (O : StairOrder A) (q : A) : op O q O.zero=O.zero := by simp [op]
theorem notLtZero {A : Type} (O : StairOrder A) (q : A) : ¬ O.lt q O.zero := by
  intro h
  by_cases e:q=O.zero
  · subst q;exact O.irrefl _ h
  · exact O.irrefl _ (O.trans h (O.zeroLt _ e))

theorem opLD {A : Type} (O : StairOrder A) (a b c : A) :
    op O a (op O b c)=op O (op O a b) (op O a c) := by
  by_cases az:a=O.zero
  · subst a;simp [opLeft]
  by_cases bz:b=O.zero
  · subst b;rw [opLeft,opRight,opLeft]
  by_cases ba:O.lt b a
  · have ab:op O a b=b:=by simp [op,ba]
    rw [ab]
    by_cases cb:O.lt c b
    · have ca:=O.trans cb ba
      simp [op,az,bz,cb,ca]
    · have bc:op O b c=O.zero:=by simp [op,bz,cb]
      rw [bc,opRight]
      by_cases ca:O.lt c a
      · rw [show op O a c=c by simp [op,ca],bc]
      · rw [show op O a c=O.zero by simp [op,az,ca],opRight]
  · have ab:op O a b=O.zero:=by simp [op,az,ba]
    rw [ab,opLeft]
    have h : a=b∨O.lt a b := (O.tri b a).elim (fun h=>False.elim (ba h)) (fun h=>h.elim (fun e=>Or.inl e.symm) Or.inr)
    by_cases ca:O.lt c a
    · have cb:O.lt c b:=h.elim (fun e=>e ▸ ca) (fun e=>O.trans ca e)
      rw [show op O b c=c by simp [op,cb]]
    · have ac:op O a c=O.zero:=by simp [op,az,ca]
      rw [ac]
      by_cases cb:O.lt c b
      · rw [show op O b c=c by simp [op,cb],ac]
      · rw [show op O b c=O.zero by simp [op,bz,cb],opRight]

theorem stepExact {A : Type} (O : StairOrder A) (p q : A) :
    NativeRankFaithfulProductMap.Step (op O) O.zero p q ↔ O.lt p q := by
  constructor
  · rintro ⟨h,s,e⟩
    unfold op at e
    split at e
    · rename_i hs
      rcases hs with z|z
      · exact False.elim (h z)
      · rw [←e];exact z
    · rw [←e];exact O.zeroLt q h
  · intro h
    have ne:q≠O.zero:=fun e=>notLtZero O p (e ▸ h)
    exact ⟨ne,p,by simp [op,h]⟩

def Power := {r : LimitRow // ∃ i,r=limitStair i}
def powRepr (i : Nat) : Power := ⟨limitStair i,i,rfl⟩
def powZero : Power := powRepr 0
def powMul (C : OrdinaryTables) (q s : Power) : Power :=
  ⟨limitMul C q.val s.val,by
    obtain ⟨i,ei⟩:=q.property;obtain ⟨j,ej⟩:=s.property
    exact ⟨stairProduct i j,by rw [ei,ej,limitStairHom]⟩⟩

theorem powReprInj : Function.Injective powRepr := fun _ _ e=>limitStairInj (congrArg Subtype.val e)
theorem powReprSurj : Function.Surjective powRepr := fun q=>by
  obtain ⟨i,ei⟩:=q.property
  exact ⟨i,Subtype.ext ei.symm⟩
theorem powMulExact (C : OrdinaryTables) (a b : Nat) :
    powMul C (powRepr a) (powRepr b)=powRepr (stairProduct a b) :=
  Subtype.ext (limitStairHom C a b)

/-- Intrinsic recognizer: a proper row fixes exactly its strictly
    lower complementary powers. The active test rejects zero-left
    identity, which otherwise fixes everything. -/
def powLt (C : OrdinaryTables) (p q : Power) := q≠powZero ∧ powMul C q p=p

theorem powLtExact (C : OrdinaryTables) (a b : Nat) : powLt C (powRepr a) (powRepr b)↔a<b := by
  unfold powLt
  rw [powMulExact]
  constructor
  · rintro ⟨h,e⟩
    have hb:b≠0:=fun e=>h (congrArg powRepr e)
    have ee:=powReprInj e
    unfold stairProduct at ee
    by_cases lt:a<b
    · exact lt
    · simp [hb,lt] at ee;omega
  · intro h
    exact ⟨fun e=>by have z:=powReprInj e;omega,congrArg powRepr (by simp [stairProduct,h])⟩

theorem powWF (C : OrdinaryTables) : WellFounded (powLt C) := by
  have ac : ∀ n,Acc (powLt C) (powRepr n) := by
    intro n;induction n using Nat.strongRecOn with
    | ind n ih=>
      apply Acc.intro;intro p h
      obtain ⟨m,rfl⟩:=powReprSurj p
      exact ih m ((powLtExact C m n).mp h)
  exact WellFounded.intro (fun p=>by obtain ⟨n,rfl⟩:=powReprSurj p;exact ac n)

def powerOrder (C : OrdinaryTables) : StairOrder Power where
  zero:=powZero
  lt:=powLt C
  trans:=by
    intro a b c ab bc
    obtain ⟨i,rfl⟩:=powReprSurj a
    obtain ⟨j,rfl⟩:=powReprSurj b
    obtain ⟨k,rfl⟩:=powReprSurj c
    exact (powLtExact C _ _).mpr (Nat.lt_trans ((powLtExact C _ _).mp ab) ((powLtExact C _ _).mp bc))
  irrefl:=by intro a h;obtain ⟨i,rfl⟩:=powReprSurj a;exact Nat.lt_irrefl i ((powLtExact C i i).mp h)
  tri:=by
    intro a b
    obtain ⟨i,rfl⟩:=powReprSurj a
    obtain ⟨j,rfl⟩:=powReprSurj b
    rcases Nat.lt_trichotomy i j with h|rfl|h
    · exact Or.inl ((powLtExact C _ _).mpr h)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ((powLtExact C _ _).mpr h))
  zeroLt:=by
    intro a h
    obtain ⟨i,rfl⟩:=powReprSurj a
    exact (powLtExact C 0 i).mpr (Nat.pos_of_ne_zero (fun e=>h (congrArg powRepr e)))
  wf:=powWF C

theorem powerOrderActual (C : OrdinaryTables) (q s : Power) : op (powerOrder C) q s=powMul C q s := by
  obtain ⟨i,rfl⟩:=powReprSurj q
  obtain ⟨j,rfl⟩:=powReprSurj s
  rw [powMulExact]
  unfold op
  change (if powRepr i=powRepr 0∨powLt C (powRepr j) (powRepr i) then powRepr j else powRepr 0)=powRepr (stairProduct i j)
  have e:powRepr i=powRepr 0↔i=0:=⟨fun h=>powReprInj h,congrArg powRepr⟩
  rw [e,powLtExact]
  unfold stairProduct
  split <;> rfl

/-- One uniform higher-dimensional operation: decide the first
    different component by actual prior native row covariance,
    reset the suffix solely by taking it from the right operand. -/
def lexLt {A B : Type} (O : StairOrder A) (P : StairOrder B) (p q : A×B) :=
  O.lt p.1 q.1 ∨ (p.1=q.1 ∧ P.lt p.2 q.2)

theorem lexWF {A B : Type} (O : StairOrder A) (P : StairOrder B) : WellFounded (lexLt O P) := by
  have ac : ∀ a b,Acc (lexLt O P) (a,b) := by
    intro a
    induction a using O.wf.induction with
    | h a ih=>
      intro b
      induction b using P.wf.induction with
      | h b jh=>
        apply Acc.intro;intro p h
        rcases p with ⟨c,d⟩
        rcases h with e|⟨e,lt⟩
        · exact ih c e d
        · change c=a at e;subst c;exact jh d lt
  exact WellFounded.intro (fun p=>ac p.1 p.2)

def lexOrder {A B : Type} (O : StairOrder A) (P : StairOrder B) : StairOrder (A×B) where
  zero:=(O.zero,P.zero)
  lt:=lexLt O P
  trans:=by
    intro a b c ab bc
    rcases ab with h|⟨e,h⟩
    · rcases bc with k|⟨f,_⟩
      · exact Or.inl (O.trans h k)
      · exact Or.inl (f ▸ h)
    · rcases bc with k|⟨f,k⟩
      · exact Or.inl (e.symm ▸ k)
      · exact Or.inr ⟨e.trans f,P.trans h k⟩
  irrefl:=fun a h=>h.elim (O.irrefl a.1) (fun k=>P.irrefl a.2 k.2)
  tri:=by
    intro a b
    rcases O.tri a.1 b.1 with lt|eq|lt
    · exact Or.inl (Or.inl lt)
    · rcases P.tri a.2 b.2 with lt|e|lt
      · exact Or.inl (Or.inr ⟨eq,lt⟩)
      · exact Or.inr (Or.inl (Prod.ext eq e))
      · exact Or.inr (Or.inr (Or.inr ⟨eq.symm,lt⟩))
    · exact Or.inr (Or.inr (Or.inl lt))
  zeroLt:=by
    intro a h
    by_cases eq:a.1=O.zero
    · exact Or.inr ⟨eq.symm,P.zeroLt _ (fun e=>h (Prod.ext eq e))⟩
    · exact Or.inl (O.zeroLt _ eq)
  wf:=lexWF O P

#print axioms opLD
#print axioms powerOrderActual
#print axioms lexOrder
#print axioms stepExact
end
end NativeAlgebraLexScope
