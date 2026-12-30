import OriginalSeedRecoder.Arithmetic.PRAPrivate

/-!
The two variable digits really select the required branch in any model.
Only recurrences for the actual remainder and fifth functions are needed,
not a division algorithm or an external truth predicate for arithmetic.
-/
namespace Aperture.PRA.Exec
open Code (remainder fifth)
variable {M : Type} [Ops M] [Model M]

theorem litInjective (a b : Nat) (h : (lit a : M) = lit b) : a = b := by
  induction a generalizing b with
  | zero =>
    cases b
    · rfl
    · exact False.elim (Equations.nz _ h.symm)
  | succ a ih =>
    cases b
    · exact False.elim (Equations.nz _ h)
    · exact congrArg Nat.succ (ih _ (Equations.inj _ _ h))

theorem eqvLit (a b : Nat) (x y : M) :
    eqv (lit a) (lit b) x y = if a = b then x else y := by
  split
  · exact eqvHit _ _ (by subst_vars; rfl)
  · rename_i h; exact eqvMiss _ _ (fun e => h (litInjective _ _ e))

theorem condLit (a : Nat) (x y : M) :
    cond (lit a) x y = if a = 0 then x else y := by
  cases a
  · exact condZ _ _
  · exact condS _ _ _

theorem ltLit {a b : Nat} (h : a < b) : (lit a : M) <ₚ lit b := by
  induction b with
  | zero => contradiction
  | succ b ih =>
    cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with
    | inl e => subst b; exact leR (S (lit a))
    | inr e => exact leTrans (ih e) (leStep _)

theorem leOrLt (x y : M) : x ≤ₚ y ∨ y <ₚ x := by
  by_cases h : x ⊖ₚ y = Z
  · exact .inl h
  · right
    have e := addBack x y h
    rw [← pos h,addComm,addS,← addSucc] at e
    exact e ▸ leParts (S y) (P (x ⊖ₚ y))

theorem remZ (n : M) : at2 remainder Z n = Z := by
  unfold at2 remainder
  rw [Equations.recZ,Equations.zero]

theorem remS (x n : M) : at2 remainder (S x) n =
    eqv (S (at2 remainder x n)) n Z (S (at2 remainder x n)) := by
  unfold at2 remainder
  rw [Equations.recS,eqvE]
  simp only [pra_eval]

theorem fifthZ : at1 fifth Z = (Z : M) := by
  unfold at1 fifth
  rw [Equations.recZ,Equations.zero]

theorem fifthS (x : M) : at1 fifth (S x) =
    eqv (at2 remainder x (lit 5)) (lit 4) (S (at1 fifth x)) (at1 fifth x) := by
  unfold at1 fifth
  rw [Equations.recS,eqvE]
  simp only [pra_eval]

theorem remSmall (x n : M) (h : x <ₚ n) : at2 remainder x n = x := by
  refine Model.induction (fun i => i <ₚ n → at2 remainder i n = i) (by pra_matrix)
    (fun _ => remZ _) ?_ x h
  intro i ih e
  rw [remS,ih (leTrans (leStep _) e),eqvMiss _ _ (ltNe e)]

theorem pickBound (a l : M) : pick a l ≤ₚ P (F l) := by
  unfold pick
  cases leOrLt (P (F l)) a with
  | inl e => rw [large e]; exact leR _
  | inr e => rw [small e]; exact leTrans (leStep _) e

theorem pickRem (a l m : M) (e : F m = F l) :
    at2 remainder (pick a l) (F m) = pick a l := by
  rw [e]
  have h := pickBound a l
  cases casesZS (F l) with
  | inl z =>
    rw [z,predZ,LEq,subZ] at h
    rw [h,remZ]
  | inr u =>
    obtain ⟨n,z⟩ := u
    rw [z,predS] at h
    rw [z]
    exact remSmall _ _ (leSucc h)

def timesFive (i : M) := (i ⊕ₚ i) ⊕ₚ (i ⊕ₚ (i ⊕ₚ i))

theorem fiveS (i : M) : timesFive (S i) = S (S (S (S (S (timesFive i))))) := by
  simp only [timesFive,addS,addSucc]

omit [Model M] in
theorem nextLit (n : Nat) : S (lit n : M) = lit (n+1) := rfl

theorem fiveDecodes (i : M) :
    at2 remainder (timesFive i) (lit 5) = lit 0 ∧ at1 fifth (timesFive i) = i := by
  refine Model.induction (fun t => at2 remainder (timesFive t) (lit 5) = lit 0 ∧
    at1 fifth (timesFive t) = t) (by unfold timesFive; pra_matrix) ?_ ?_ i
  · simp only [timesFive,addZ,remZ,fifthZ,lit,true_and]
  · intro t ih
    simp (config := { decide := true }) only [fiveS,fifthS,remS,ih,nextLit,eqvLit,ite_true,ite_false,and_true]
    rfl

def ticket (h : M) (t : Nat) (a : M) := pairN h (pairN (lit t) a)

theorem pickChoice (d x k i h l m : M) (e : F m = F l) :
    build d x k (bodyDigit (ticket h 0 i) l) h m = read m (pick i l) k := by
  simp only [build,bodyDigit,ticket,fstPair,sndPair,condLit,ite_true]
  cases casesZS h with
  | inl z => rw [z,condZ,condZ,pickRem i l m e]
  | inr z =>
    obtain ⟨n,z⟩ := z
    rw [z,condS,condS]
    have q := fiveDecodes (pick i l)
    unfold timesFive at q
    rw [q.1,q.2,condLit,ite_eq_left rfl,pickRem i l m e]

theorem hitChoice (g d x k c h z r : M) (e : c ≤ₚ g) :
    wire g d x k h z r (wireDigit (ticket h 1 c)) = hit d c x k z r := by
  simp (config := { decide := true }) only [wire,wireDigit,ticket,fstPair,sndPair,
    condLit,eqvLit,ite_true,ite_false]
  have t := remSmall _ _ (leSucc e)
  cases casesZS h with
  | inl zero => rw [zero,condZ,condS,condZ,predS,t]
  | inr a =>
    obtain ⟨i,a⟩ := a
    rw [a,condS,condS,condS]
    have ne : S (S (S c)) ≠ lit 1 := fun q => Equations.nz _ (Equations.inj _ _ q)
    have ne' : S (S (S c)) ≠ lit 2 :=
      fun q => Equations.nz _ (Equations.inj _ _ (Equations.inj _ _ q))
    rw [eqvMiss _ _ ne,eqvMiss _ _ ne']
    have f : S (S (S c)) ⊖ₚ lit 3 = c := by rw [lit,subSS,lit,subSS,lit,subSS,lit,subZ]
    rw [f,t]

theorem blankChoice (g d x k a h z r : M) :
    wire g d x k h z r (wireDigit (ticket h 0 a)) =
      out (guardBox d (gapAt z) (flip r) x) k := by
  simp only [wireDigit,ticket,fstPair,sndPair,condLit,ite_true]
  rw [wire,condLit,ite_eq_left rfl]

theorem arrowChoice (g d x k a h z r : M) :
    wire g d x k (S h) z r (wireDigit (ticket (S h) 2 a)) =
      out (protect d (frame 5 (pairN h (pairN h (pairN z (pairN r x)))))) k := by
  simp (config := { decide := true }) only [wireDigit,wire,ticket,fstPair,sndPair,eqvLit,
    predS,condLit,condS,ite_true,ite_false]

theorem pairChoice (g d x k a h z r : M) :
    wire g d x k (S h) z r (wireDigit (ticket (S h) 3 a)) =
      out (protect d (frame 6 (pairN h (pairN z (pairN r x))))) k := by
  simp (config := { decide := true }) only [wireDigit,wire,ticket,fstPair,sndPair,eqvLit,
    predS,condLit,condS,ite_true,ite_false]

theorem literalRem {t : Nat} (h : t < 5) :
    at2 remainder (lit t) (lit 5) = (lit t : M) := remSmall _ _ (ltLit h)

theorem bindChoice (d x k a h l m : M) :
    build d x k (bodyDigit (ticket (S h) 1 a) l) (S h) m =
      out (protect d (frame 4 (pairN h m))) k := by
  have r := literalRem (M:=M) (t:=1) (by decide)
  simp (config := { decide := true }) only [bodyDigit,build,ticket,fstPair,sndPair,eqvLit,
    predS,condLit,condS,ite_true,ite_false,r]

theorem feedChoice (d x k a h l m : M) :
    build d x k (bodyDigit (ticket (S h) 2 a) l) (S h) m =
      out x (put 1 (pairN h m) (put 2 (pairN h m) k)) := by
  have r := literalRem (M:=M) (t:=2) (by decide)
  simp (config := { decide := true }) only [bodyDigit,build,ticket,fstPair,sndPair,eqvLit,
    predS,condLit,condS,ite_true,ite_false,r]

theorem sealChoice (d x k a h l m : M) :
    build d x k (bodyDigit (ticket (S h) 3 a) l) (S h) m =
      out x (put 1 (pairN h m) (put 5 (lit 0)
        (put 7 (pairN d (pairN (lit 0) (lit 0))) k))) := by
  have r := literalRem (M:=M) (t:=3) (by decide)
  simp (config := { decide := true }) only [bodyDigit,build,ticket,fstPair,sndPair,eqvLit,
    predS,condLit,condS,ite_true,ite_false,r]

theorem replayChoice (d x k a h l m : M) :
    build d x k (bodyDigit (ticket (S h) 4 a) l) (S h) m =
      out x (put 1 (pairN h m) (put 5 (lit 0)
        (put 6 (pairN d (pairN (lit (Graded.Code.link (Graded.gap 1))) (lit 1))) k))) := by
  have r := literalRem (M:=M) (t:=4) (by decide)
  simp (config := { decide := true }) only [bodyDigit,build,ticket,fstPair,sndPair,eqvLit,
    predS,condLit,condS,ite_false,r]

#print axioms pickChoice
#print axioms hitChoice
#print axioms fiveDecodes
end Aperture.PRA.Exec
