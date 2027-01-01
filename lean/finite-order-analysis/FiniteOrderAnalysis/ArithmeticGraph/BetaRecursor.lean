import FiniteOrderAnalysis.ArithmeticGraph.BetaExtension
set_option maxHeartbeats 300000

/-! Finite beta traces compute exactly the actual PR recursion
graph in the arbitrary source Henkin quotient. -/
namespace Aperture.Names.Mixed.Numerics
open Z3Source Z3Source.Diagram Bridge Formula
noncomputable section
variable {B : Base} {n : Nat}
variable {Y : Type} {a : Y→Assign.Map}

theorem Term.recValue (p : PR n) (s : PR (n+2)) (xs : Args B n)
    {f : Y→Q B} (ff : Term a f) (rr : Rich a) :
    Term a (fun z=>eval B (.recN p s) (addArg (f z) xs)) := by
  apply Term.application
  intro i
  cases i using Fin.cases with
  | zero=>exact ff
  | succ i=>exact Term.fixed rr (xs i)

def RecVal (p : PR n) (s : PR (n+2)) (xs : Args B n) (i : Q B) :=
  eval B (.recN p s) (addArg i xs)

theorem recPrefix (p : PR n) (s : PR (n+2)) (xs : Args B n) (k : Q B) :
    ∃ b c, ∀ i, i≤k → Beta b c i (RecVal p s xs i) := by
  refine inductionQ (P:=fun t=>∃ b c, ∀ i, i≤t → Beta b c i (RecVal p s xs i)) ?_ ?_ ?_ k
  · apply someQ; apply someQ; apply allQ; apply Form.arr
    · exact seenLe (Term.here B _) (Term.fourth B base)
    · exact Form.beta (Term.third B _) (Term.prior B _) (Term.here B _)
        (Term.recValue p s xs (Term.here B _) (by repeat' first | apply Rich.next | apply root))
  · obtain ⟨b,c,_,h⟩:=betaExtend 0 0 0 (RecVal p s xs 0)
    refine ⟨b,c,?_⟩
    intro i hi
    have e : i=0 := by
      apply Classical.byContradiction
      intro he
      exact (not_lt hi (lt_of_le (zero_le i) (Ne.symm he)))
    subst i
    exact h
  · intro t h
    obtain ⟨b,c,all⟩:=h
    obtain ⟨b',c',old,last⟩:=betaExtend b c (S t) (RecVal p s xs (S t))
    refine ⟨b',c',?_⟩
    intro i hi
    by_cases e : i=S t
    · subst i; exact last
    · have l := lt_of_le hi e
      exact old i _ l (all i (le_of_lt_s l))

def RecTrace (p : PR n) (s : PR (n+2)) (xs : Args B n) (k y : Q B) : Prop :=
  ∃ b c, Beta b c 0 (eval B p xs) ∧
    (∀ i, i<k → ∃ u v, Beta b c i u ∧ Beta b c (S i) v ∧
      eval B s (addArg u (addArg i xs))=v) ∧
    Beta b c k y

theorem recPredicate (p : PR n) (s : PR (n+2)) (xs : Args B n) (b c k : Q B) :
    Predicate B (fun i=>i≤k→Beta b c i (RecVal p s xs i)) := by
  apply Form.arr
  · exact seenLe (Term.here B _) (Term.fixed (root.next .nat) k)
  · exact Form.beta (Term.fixed (root.next .nat) b) (Term.fixed (root.next .nat) c)
      (Term.here B _) (Term.recValue p s xs (Term.here B _) (root.next .nat))

theorem recTraceSound (p : PR n) (s : PR (n+2)) (xs : Args B n) (k y : Q B) :
    RecTrace p s xs k y → RecVal p s xs k=y := by
  rintro ⟨b,c,start,step,last⟩
  have zero : Beta b c 0 (RecVal p s xs 0) := by
    have e : RecVal p s xs 0 = eval B p xs := evBase p s xs
    rw [e]; exact start
  have next (i : Q B) (h : i≤k→Beta b c i (RecVal p s xs i)) (hi : S i≤k) :
      Beta b c (S i) (RecVal p s xs (S i)) := by
    have old := h (le_trans (le_s _) hi)
    obtain ⟨u,v,hu,hv,hs⟩:=step i hi
    have eq := betaUnique hu old
    subst u
    have e : RecVal p s xs (S i)=v := (evStep p s i xs).trans hs
    exact Eq.mp (congrArg (Beta b c (S i)) e.symm) hv
  have actual : k≤k→Beta b c k (RecVal p s xs k) :=
    inductionQ (B:=B) (P:=fun i=>i≤k→Beta b c i (RecVal p s xs i))
      (recPredicate p s xs b c k) (fun _=>zero) next k
  exact betaUnique (actual (le_refl _)) last

theorem recTraceComplete (p : PR n) (s : PR (n+2)) (xs : Args B n) (k y : Q B) :
    RecVal p s xs k=y → RecTrace p s xs k y := by
  intro eq
  obtain ⟨b,c,h⟩:=recPrefix p s xs k
  refine ⟨b,c,?_ ,?_ ,eq ▸ h k (le_refl _)⟩
  · have e : RecVal p s xs 0 = eval B p xs := evBase p s xs
    rw [←e]; exact h 0 (zero_le _)
  · intro i hi
    exact ⟨RecVal p s xs i,RecVal p s xs (S i),
      h i (lt_le hi),h (S i) hi,(evStep p s i xs).symm⟩

theorem recTraceExact (p : PR n) (s : PR (n+2)) (xs : Args B n) (k y : Q B) :
    RecTrace p s xs k y ↔ RecVal p s xs k=y :=
  ⟨recTraceSound p s xs k y,recTraceComplete p s xs k y⟩

#print axioms recPrefix
#print axioms recTraceExact
end
end Aperture.Names.Mixed.Numerics
