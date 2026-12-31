import ParameterFreeReadersCoding.ChronologicalCombinators

namespace ParameterFreeReaders.CPS
open Aperture.Bridge

/-- Use a variable referring to the precomputed CPS closure as the
canonical syntax for running a value-computation. -/
def ValueHandles (op : Op) (p : PR 2) (g : Nat → Nat) (c : Value)
    (q : Nat) (k : Value) (R : Value → Prop) :=
  CompHandles op p g (.var 0) [c] q k R

theorem CompHandles.transport {op p g t E t' E' q k R}
    (h : CompHandles op p g t E q k R)
    (hm : ∀ v r, RunComp op g t E (storeCode (streamPrefix g q)) k q v r →
      RunComp op g t' E' (storeCode (streamPrefix g q)) k q v r) :
    CompHandles op p g t' E' q k R := by
  rcases h with ⟨i,r,hf,hr⟩|⟨a,r,ha,hg,hq,hx⟩
  · exact Or.inl ⟨i,r,hf,hm _ _ hr⟩
  · exact Or.inr ⟨a,r,ha,hg,hq,fun f v s z hf hg => hm _ _ (hx f v s z hf hg)⟩

theorem runCompVar {op g c i E s k q v r}
    (he : E[i]?=some c) :
    RunComp op g (.var i) E s k q v r ↔ RunValueComp op g c s k q v r := by
  constructor
  · rintro ⟨a,f,ha,hf,hg⟩
    cases ha with
    | var ha => rw [he] at ha; cases ha; exact ⟨f,hf,hg⟩
  · rintro ⟨f,hf,hg⟩
    exact ⟨c,f,.var he,hf,hg⟩

theorem ValueHandles.inEnv {op p g c q k R i E}
    (h : ValueHandles op p g c q k R) (he : E[i]?=some c) :
    CompHandles op p g (.var i) E q k R := by
  exact CompHandles.transport h (fun _ _ hr =>
    (runCompVar he).mpr ((runCompVar (show [c][0]?=some c from rfl)).mp hr))

theorem valueHandlesOfEval {op p g c q k R t E}
    (hc : Stream.Eval op g t E q c q)
    (h : ValueHandles op p g c q k R) :
    CompHandles op p g t E q k R := by
  apply CompHandles.transport h
  intro v r hr
  obtain ⟨f,hf,hg⟩ := (runCompVar (show [c][0]?=some c from rfl)).mp hr
  exact ⟨c,f,hc,hf,hg⟩

theorem evalDet {op g t E q c r c' r'}
    (h : Stream.Eval op g t E q c r) (h' : Stream.Eval op g t E q c' r') : c=c' ∧ r=r' := by
  have key : ∀ c' r', Stream.Eval op g t E q c' r' → c=c' ∧ r=r' := by
    apply Stream.Eval.rec
      (motive_1 := fun t E q c r _ => ∀ c' r', Stream.Eval op g t E q c' r' → c=c' ∧ r=r')
      (motive_2 := fun f a q c r _ => ∀ c' r', Stream.Apply op g f a q c' r' → c=c' ∧ r=r')
      (motive_3 := fun f i n a q c r _ => ∀ c' r', Stream.Iterate op g f i n a q c' r' → c=c' ∧ r=r')
      _ _ _ _ _ _ _ _ _ _ _ _ h
    · intro i e v q he c' r' h'
      cases h' with
      | var he' => rw [he] at he'; cases he'; exact ⟨rfl,rfl⟩
    · intro n e q c' r' h'; cases h'; exact ⟨rfl,rfl⟩
    · intro t e q c' r' h'; cases h'; exact ⟨rfl,rfl⟩
    · intro t e q c' r' h'; cases h'; exact ⟨rfl,rfl⟩
    · intro e q c' r' h'; cases h'; exact ⟨rfl,rfl⟩
    · intro f x e v a w q r s z hf hx ha ifun ix ia c' r' h'
      cases h' with
      | app hf' hx' ha' =>
        obtain ⟨rfl,rfl⟩ := ifun _ _ hf'
        obtain ⟨rfl,rfl⟩ := ix _ _ hx'
        exact ia _ _ ha'
    · intro t e b ρ v q r z ht hb it ib c' r' h'
      cases h' with
      | spec ht' hb' =>
        obtain ⟨he,rfl⟩ := it _ _ ht'
        cases he
        exact ib _ _ hb'
    · intro n z s e k a f v q r u w j hn hz hs hi in' iz is ii c' r' h'
      cases h' with
      | recur hn' hz' hs' hi' =>
        obtain ⟨he,rfl⟩ := in' _ _ hn'
        cases he
        obtain ⟨rfl,rfl⟩ := iz _ _ hz'
        obtain ⟨rfl,rfl⟩ := is _ _ hs'
        exact ii _ _ hi'
    · intro c t u e a b q r s ht hu it iu c' r' h'
      cases h' with
      | prim ht' hu' =>
        obtain ⟨he,rfl⟩ := it _ _ ht'
        cases he
        obtain ⟨he,rfl⟩ := iu _ _ hu'
        cases he
        exact ⟨rfl,rfl⟩
    · intro t e a v q r h ih c' r' h'
      cases h' with
      | beta h' => exact ih _ _ h'
    · intro f i z q c' r' h'
      cases h'; exact ⟨rfl,rfl⟩
    · intro f i n z a b v q r s w ha hb hi ia ib ii c' r' h'
      cases h' with
      | succ ha' hb' hi' =>
        obtain ⟨rfl,rfl⟩ := ia _ _ ha'
        obtain ⟨rfl,rfl⟩ := ib _ _ hb'
        exact ii _ _ hi'
  exact key _ _ h'

theorem valueHandlesFromEval {op p g c q k R t E}
    (hc : Stream.Eval op g t E q c q)
    (h : CompHandles op p g t E q k R) :
    ValueHandles op p g c q k R := by
  apply CompHandles.transport h
  intro v r hr
  obtain ⟨a,f,ha,hf,hg⟩ := hr
  obtain ⟨rfl,_⟩ := evalDet hc ha
  exact ⟨_,_,.var rfl,hf,hg⟩

def loopBody : Term :=
  bind (.var 0) (bind (.app (.var 3) (.var 2)) (.app (.var 0) (.var 1)))

def loopAppend (E : List Value) (ρ : Nat → Nat) (base : Value) (i : Nat) : Value :=
  lambdaValue (loopBody.rename (Ty.liftRen (Ty.liftRen ρ))) (base::.num i::E)

def buildLoop (E : List Value) (ρ : Nat → Nat) (base : Value) (start : Nat) : Nat → Value
  | 0 => base
  | n+1 => loopAppend E ρ (buildLoop E ρ base start n) (start+n)

theorem buildLoopShift (E : List Value) (ρ : Nat → Nat) (base : Value) (start n : Nat) :
    buildLoop E ρ (loopAppend E ρ base start) (start+1) n=buildLoop E ρ base start (n+1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [buildLoop,ih]
    rw [show start+1+n=start+(n+1) by omega]

theorem buildLoopIter (op : Op) (g : Nat → Nat) (E : List Value)
    (ρ : Nat → Nat) (base : Value) (start n q : Nat) :
    Stream.Iterate op g (lambdaValue (loopStep.rename ρ) E) start n base q (buildLoop E ρ base start n) q := by
  induction n generalizing base start with
  | zero => exact .zero
  | succ n ih =>
    rw [←buildLoopShift]
    exact .succ (.beta .lam) (.beta .lam) (ih _ _)

end ParameterFreeReaders.CPS
