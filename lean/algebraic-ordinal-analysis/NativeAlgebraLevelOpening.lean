import NativeAlgebraCNFOperational
import NativeAlgebraShortlex
namespace NativeAlgebraLexScope
noncomputable section
open Classical
set_option maxHeartbeats 600000
set_option maxRecDepth 100000

def levelLt {X : Nat→Type} (O : ∀ n,StairOrder (X n)) (p q : Σ n,X n) :=
  p.1<q.1∨∃ e:p.1=q.1,(O q.1).lt (e ▸ p.2) q.2

theorem levelWF {X : Nat→Type} (O : ∀ n,StairOrder (X n)) : WellFounded (levelLt O) := by
  have ac : ∀ n,∀ a:X n,Acc (levelLt O) ⟨n,a⟩ := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih=>
      intro a
      induction a using (O n).wf.induction with
      | h a ai=>
        apply Acc.intro
        intro p st
        rcases p with ⟨m,b⟩
        rcases st with lt|⟨e,lt⟩
        · exact ih m lt b
        · change m=n at e;subst m;exact ai b lt
  exact WellFounded.intro (fun p=>ac p.1 p.2)

def levelOrder {X : Nat→Type} (O : ∀ n,StairOrder (X n)) : StairOrder (Σ n,X n) where
  zero:=⟨0,(O 0).zero⟩
  lt:=levelLt O
  trans:=by
    intro a b c h k
    rcases a with ⟨i,a⟩;rcases b with ⟨j,b⟩;rcases c with ⟨l,c⟩
    rcases h with h|⟨e,h⟩
    · rcases k with k|⟨f,k⟩
      · exact Or.inl (Nat.lt_trans h k)
      · exact Or.inl (by change j=l at f;change i<j at h;change i<l;omega)
    · change i=j at e;subst i
      rcases k with k|⟨f,k⟩
      · exact Or.inl k
      · change j=l at f;subst j
        exact Or.inr ⟨rfl,(O l).trans h k⟩
  irrefl:=by
    intro a h
    rcases h with h|⟨e,h⟩
    · exact Nat.lt_irrefl _ h
    · exact (O a.1).irrefl a.2 h
  tri:=by
    intro a b
    rcases a with ⟨i,a⟩;rcases b with ⟨j,b⟩
    rcases Nat.lt_trichotomy i j with lt|e|lt
    · exact Or.inl (Or.inl lt)
    · subst i
      rcases (O j).tri a b with lt|eq|lt
      · exact Or.inl (Or.inr ⟨rfl,lt⟩)
      · subst a;exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr ⟨rfl,lt⟩))
    · exact Or.inr (Or.inr (Or.inl lt))
  zeroLt:=by
    intro a h
    rcases a with ⟨n,a⟩
    cases n with
    | succ n=>exact Or.inl (Nat.zero_lt_succ _)
    | zero=>exact Or.inr ⟨rfl,(O 0).zeroLt _ (fun e=>h (congrArg (fun a : X 0=>(⟨0,a⟩:Σ n,X n)) e))⟩
  wf:=levelWF O

/-- The all-level carrier retains explicit finite syntactic levels
    and actual recursively generated words, not ordinal labels. -/
def AllLevels (P : Σ A : Type,ProductAlgebra A) := Σ n,(RunBundle P n).1
def allZero (P : Σ A : Type,ProductAlgebra A) : AllLevels P := ⟨0,P.2.zero⟩

def allDetect (P : Σ A : Type,ProductAlgebra A) (p q : AllLevels P) :=
  p.1<q.1∨∃ e:p.1=q.1,detected (RunBundle P q.1).2.mul (RunBundle P q.1).2.zero (e ▸ p.2) q.2

def allMul (P : Σ A : Type,ProductAlgebra A) (q s : AllLevels P) : AllLevels P :=
  if q=allZero P∨allDetect P s q then s else allZero P

def openedMul (P : Σ A : Type,ProductAlgebra A) : Option (AllLevels P)→Option (AllLevels P)→Option (AllLevels P)
  | none,none=>some (allZero P)
  | none,some s=>some s
  | some q,none=>if q=allZero P then none else some (allZero P)
  | some q,some s=>some (allMul P q s)

def witnessOrder (P : Σ A : Type,ProductAlgebra A) (h : ∃ O : StairOrder P.1,Interp P.2 O) (n : Nat) :=
  Classical.choose (runOrder P h n)
theorem witnessInterp (P : Σ A : Type,ProductAlgebra A) (h : ∃ O : StairOrder P.1,Interp P.2 O) (n : Nat) :
    Interp (RunBundle P n).2 (witnessOrder P h n) := Classical.choose_spec (runOrder P h n)

theorem allDetectExact (P : Σ A : Type,ProductAlgebra A) (h : ∃ O : StairOrder P.1,Interp P.2 O) (p q : AllLevels P) :
    allDetect P p q↔levelLt (witnessOrder P h) p q := by
  unfold allDetect levelLt
  have eq:=witnessInterp P h q.1
  rw [eq.zero,eq.exact]
  constructor
  · intro z;rcases z with k|⟨e,k⟩
    · exact Or.inl k
    · exact Or.inr ⟨e,(detectedExact _ _ _).mp k⟩
  · intro z;rcases z with k|⟨e,k⟩
    · exact Or.inl k
    · exact Or.inr ⟨e,(detectedExact _ _ _).mpr k⟩

def allOrder (P : Σ A : Type,ProductAlgebra A) (h : ∃ O : StairOrder P.1,Interp P.2 O) : StairOrder (AllLevels P) :=
  levelOrder (witnessOrder P h)

theorem allZeroExact (P : Σ A : Type,ProductAlgebra A) (h : ∃ O : StairOrder P.1,Interp P.2 O) :
    allZero P=(allOrder P h).zero := by
  change (⟨0,P.2.zero⟩:AllLevels P)=⟨0,(witnessOrder P h 0).zero⟩
  have e: P.2.zero=(witnessOrder P h 0).zero := (witnessInterp P h 0).zero
  rw [e]

theorem allMulExact (P : Σ A : Type,ProductAlgebra A) (h : ∃ O : StairOrder P.1,Interp P.2 O) :
    allMul P=op (allOrder P h) := by
  funext a b
  unfold allMul op
  rw [allZeroExact P h,allDetectExact P h]
  rfl

theorem openedMulExact (P : Σ A : Type,ProductAlgebra A) (h : ∃ O : StairOrder P.1,Interp P.2 O) :
    openedMul P=op (openOrder (allOrder P h)) := by
  funext a b
  cases a with
  | none=>
    cases b <;> simp [openedMul,op,openOrder,openLt,allZeroExact P h]
  | some a=>
    cases b with
    | none=>simp [openedMul,op,openOrder,openLt,allZeroExact P h]
    | some b=>
      simp only [openedMul]
      rw [allMulExact P h]
      unfold op
      simp only [openOrder,Option.some.injEq,openLt]
      split <;> rfl


theorem openedLD (P : Σ A : Type,ProductAlgebra A) (h : ∃ O : StairOrder P.1,Interp P.2 O) (x y z : Option (AllLevels P)) :
    openedMul P x (openedMul P y z)=openedMul P (openedMul P x y) (openedMul P x z) := by
  rw [openedMulExact P h]
  exact opLD _ x y z

theorem openedWF (P : Σ A : Type,ProductAlgebra A) (h : ∃ O : StairOrder P.1,Interp P.2 O) :
    WellFounded (NativeRankFaithfulProductMap.Step (openedMul P) (some (allZero P))) := by
  rw [openedMulExact P h,allZeroExact P h]
  apply Subrelation.wf (r:=(openOrder (allOrder P h)).lt)
  · intro a b e;exact (stepExact _ a b).mp e
  · exact (openOrder (allOrder P h)).wf

#print axioms levelOrder
#print axioms openedMulExact
#print axioms openedLD
#print axioms openedWF
end
end NativeAlgebraLexScope
