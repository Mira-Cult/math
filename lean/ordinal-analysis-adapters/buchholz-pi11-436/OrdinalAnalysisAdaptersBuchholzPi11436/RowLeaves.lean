import OrdinalAnalysisAdaptersBuchholzPi11436.NamedAtoms
import L2Logic.Pi11Accessibility

/-! Direct literal proofs of the closure and leastness leaves for the
same named formulas as the actual finite ObjectID proof trace. -/
set_option autoImplicit false
namespace ParameterFreeReaders.ObjectID.Named
open L2Logic.L2 L2Logic.Pi11CA0.Accessibility
open L2Logic.ACA0.Context
open Aperture.Bridge

abbrev PiT := L2Logic.Pi11CA0.Extra

def guardF (other : PR 2) (i : Nat) : F :=
  canonical (buchholzAtoms other) [.var 0] [2] (guard i)

def edgeF (other : PR 2) : F :=
  canonical (buchholzAtoms other) [.var 2,.var 0] [] orderTemplate

theorem guardTr (other : PR 2) (i : Nat) :
    Tr (buchholzAtoms other) [.var 0] (guard i) (guardF other i) :=
  (canonicalSpec _ _ _ _ (by simp [names,PALogic.Spec.PA.Term.vars])).1

theorem edgeTr (other : PR 2) :
    Tr (buchholzAtoms other) [.var 2,.var 0] orderTemplate (edgeF other) :=
  (canonicalSpec _ _ _ _ (by simp)).1

theorem guardAvoidTwo (other : PR 2) (i : Nat) : 2∉allNames (guardF other i) :=
  (canonicalSpec _ _ _ _ (by simp [names,PALogic.Spec.PA.Term.vars])).2 2 (by simp)

def namedRow (other : PR 2) (i : Nat) : Data where
  x := 0
  y := 2
  numDistinct := by decide
  W := i+1
  X := 0
  distinct := by omega
  M := guardF other i
  L := edgeF other
  arithM := (guardTr other i).arith
  arithL := (edgeTr other).arith
  safeY := ((guardTr other i).substNum 0 (.var 2)
    (goodConsVar (by simp [good]) (by decide)) (by decide)
    (by simp [EvenTerm,PALogic.Spec.PA.Term.vars])
    (by simp [names,PALogic.Spec.PA.Term.vars])
    (by
      intro v hv ha
      have he : v=2 := by simpa [PALogic.Spec.PA.Term.vars] using hv
      exact False.elim (guardAvoidTwo other i (he ▸ ha)))).1
  freshY := fun h=>guardAvoidTwo other i (freeInAll _ _ h)
  freshW_M := fun h=>by have := (guardTr other i).setBound i (guardAvoid i) _ h; omega
  freshW_L := fun h=>by have := (edgeTr other).setBound 0 (by decide) _ h; omega
  freshX_M := (guardTr other i).setNonzero
  freshX_L := (edgeTr other).setNonzero

private theorem substToTwo {A : AtomFamily} {p : Formula} {P : F}
    (h : Tr A [.var 0] p P) (fresh : 2∉allNames P) :
    Tr A [.var 2] p (P.subst0 0 (.var 2)) := by
  have hh := h.substNum 0 (.var 2) (goodConsVar (by simp [good]) (by decide))
    (by decide) (by simp [EvenTerm,PALogic.Spec.PA.Term.vars]) (by simp [names,PALogic.Spec.PA.Term.vars])
    (by
      intro v hv ha
      have he : v=2 := by simpa [PALogic.Spec.PA.Term.vars] using hv
      exact False.elim (fresh (he ▸ ha)))
  exact hh.2

private theorem weakenUnderY {A : AtomFamily} {p : Formula} {P : F}
    (h : Tr A [.var 2] p P) (nb : 0∉boundNames P) : Tr A [.var 2,.var 0] (underY p) P := by
  have h0 : 0∉allNames P := by
    intro hN
    rcases allInFreeOrBound _ _ hN with hf|hb
    · have := h.scope 0 hf
      simp [names,PALogic.Spec.PA.Term.vars] at this
    · exact nb hb
  apply h.rename (liftRen Nat.succ) _
  · intro k
    cases k with
    | zero => rfl
    | succ k => cases k <;> rfl
  · intro x hx he
    simp [names,PALogic.Spec.PA.Term.vars] at he ⊢
    rcases he with rfl|rfl
    · trivial
    · contradiction


private theorem boundNamesSubst (p : F) (x : Nat) (s : NTerm) :
    boundNames (p.subst0 x s)=boundNames p := by
  induction p <;> simp_all [Form.subst0,boundNames]
  split <;> simp_all [boundNames]

theorem predGuardTr (other : PR 2) (i : Nat) :
    Tr (buchholzAtoms other) [.var 2,.var 0] (underY (guard i)) (my (namedRow other i)) := by
  have h := guardTr other i
  apply weakenUnderY (substToTwo h (guardAvoidTwo other i))
  rw [boundNamesSubst]
  exact h.noBound 0 (by decide) (by simp [names,PALogic.Spec.PA.Term.vars])

theorem closureTr (other : PR 2) (i : Nat) :
    Tr (buchholzAtoms other) [] (progress (guard i) orderTemplate (rowAtom i (.var 0)))
      (prog (namedRow other i) (i+1)) := by
  apply Tr.all (by change 0%2=0; decide) (by simp [names])
  apply Tr.imp (guardTr other i)
  apply Tr.imp
  · apply Tr.all (by change 2%2=0; decide) (by change 2∉names [.var 0]; simp [names,PALogic.Spec.PA.Term.vars])
    apply Tr.imp (edgeTr other)
    apply Tr.imp (predGuardTr other i)
    change Tr (buchholzAtoms other) [.var 2,.var 0] (rowAtom i (.var 0)) _
    exact rowAtomExact other i _ _
  · exact rowAtomExact other i _ _

def predicateF (other : PR 2) (Q : Formula) : F :=
  canonical (buchholzAtoms other) [.var 0] [2] Q

theorem predicateTr (other : PR 2) (Q : Formula) :
    Tr (buchholzAtoms other) [.var 0] Q (predicateF other Q) :=
  (canonicalSpec _ _ _ _ (by simp [names,PALogic.Spec.PA.Term.vars])).1

theorem predicateAvoidTwo (other : PR 2) (Q : Formula) : 2∉allNames (predicateF other Q) :=
  (canonicalSpec _ _ _ _ (by simp [names,PALogic.Spec.PA.Term.vars])).2 2 (by simp)

def namedPredicate (other : PR 2) (i : Nat) (Q : Formula) : Predicate (namedRow other i) where
  Q := predicateF other Q
  arith := (predicateTr other Q).arith
  freshY := fun h=>predicateAvoidTwo other Q (freeInAll _ _ h)
  freshX := (predicateTr other Q).setNonzero
  safeY := ((predicateTr other Q).substNum 0 (.var 2)
    (goodConsVar (by simp [good]) (by decide)) (by decide)
    (by simp [EvenTerm,PALogic.Spec.PA.Term.vars])
    (by simp [names,PALogic.Spec.PA.Term.vars])
    (by
      intro v hv ha
      have he : v=2 := by simpa [PALogic.Spec.PA.Term.vars] using hv
      exact False.elim (predicateAvoidTwo other Q (he ▸ ha)))).1

theorem predPredicateTr (other : PR 2) (i : Nat) (Q : Formula) :
    Tr (buchholzAtoms other) [.var 2,.var 0] (underY Q) (qy (namedPredicate other i Q)) := by
  have h:=predicateTr other Q
  apply weakenUnderY (substToTwo h (predicateAvoidTwo other Q))
  rw [boundNamesSubst]
  exact h.noBound 0 (by decide) (by simp [names,PALogic.Spec.PA.Term.vars])

theorem leastnessTr (other : PR 2) (i : Nat) (Q : Formula) :
    Tr (buchholzAtoms other) [] (leastness (guard i) orderTemplate (rowAtom i (.var 0)) Q)
      (.imp (qprog (namedRow other i) (namedPredicate other i Q)) (qresult (namedPredicate other i Q))) := by
  apply Tr.imp
  · apply Tr.all (by change 0%2=0; decide) (by simp [names])
    apply Tr.imp (guardTr other i)
    apply Tr.imp
    · apply Tr.all (by change 2%2=0; decide) (by change 2∉names [.var 0]; simp [names,PALogic.Spec.PA.Term.vars])
      exact Tr.imp (edgeTr other) (Tr.imp (predGuardTr other i) (predPredicateTr other i Q))
    · exact predicateTr other Q
  · exact Tr.all (by change 0%2=0; decide) (by simp [names]) (Tr.imp (rowAtomExact other i _ _) (predicateTr other Q))

theorem closureLeaf (other : PR 2) (i : Nat) {Γ : List F} {P : F}
    (h : rowSpec (namedRow other i)∈Γ)
    (hP : Tr (buchholzAtoms other) [] (progress (guard i) orderTemplate (rowAtom i (.var 0))) P) :
    D PiT Γ P := by
  have hp : D PiT Γ (prog (namedRow other i) (i+1)) :=
    mp ((under PiT Γ).and_left _ _) (hyp h)
  exact mp (lift ((closureTr other i).implies (by simp [good]) hP PiT)) hp

theorem leastnessLeaf (other : PR 2) (i : Nat) (Q : Formula) {Γ : List F} {P : F}
    (h : rowSpec (namedRow other i)∈Γ)
    (hP : Tr (buchholzAtoms other) [] (leastness (guard i) orderTemplate (rowAtom i (.var 0)) Q) P) :
    D PiT Γ P := by
  have hp : D PiT Γ (.imp (qprog (namedRow other i) (namedPredicate other i Q))
      (qresult (namedPredicate other i Q))) :=
    weaken (arithmeticLeastness (namedRow other i) (namedPredicate other i Q))
      (by
        intro f hf
        have e : f=rowSpec (namedRow other i) := by simpa using hf
        subst f
        exact h)
  exact mp (lift ((leastnessTr other i Q).implies (by simp [good]) hP PiT)) hp

theorem namedRowBound (other : PR 2) (i X : Nat) :
    X∈(rowSpec (namedRow other i)).freeSetVars → X≤i+1 := by
  intro h
  have hM : ∀ X∈(namedRow other i).M.freeSetVars,X≤i :=
    (guardTr other i).setBound i (guardAvoid i)
  have hL : (namedRow other i).L.freeSetVars=[] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro X h
    have b := (edgeTr other).setBound 0 (by decide) X h
    have e : X=0 := by omega
    subst X
    exact (edgeTr other).setNonzero h
  have hs : ((namedRow other i).M.subst0 (namedRow other i).x (.var (namedRow other i).y)).freeSetVars =
      (namedRow other i).M.freeSetVars := by
    generalize (namedRow other i).M=p
    generalize (namedRow other i).x=x
    generalize (namedRow other i).y=y
    induction p <;> simp_all [Form.subst0,Form.freeSetVars]
    split <;> simp_all [Form.freeSetVars]
  simp only [rowSpec,Form.and,least,prog,L2Logic.Pi11CA0.Accessibility.pred,my,mem,Form.freeSetVars,
    List.mem_append,List.mem_cons,List.not_mem_nil,or_false,List.mem_filter,bne_iff_ne,hL,hs] at h
  have hw : (namedRow other i).W=i+1 := rfl
  have hx : (namedRow other i).X=0 := rfl
  simp [hw,hx] at h
  grind

def namedBank (other : PR 2) (n : Nat) : List Data := (List.range n).map (namedRow other)

private theorem namedBankFreshGen (other : PR 2) (base n : Nat) (Γ : List F)
    (hΓ : ∀ f∈Γ, ∀ X∈f.freeSetVars,X≤base) :
    BankFresh Γ ((List.range n).map (fun j=>namedRow other (base+j))) := by
  induction n generalizing Γ base with
  | zero => trivial
  | succ n ih =>
    rw [List.range_succ_eq_map]
    simp only [List.map_cons,List.map_map,Function.comp_def,Nat.add_zero]
    change BankFresh Γ (namedRow other base :: (List.range n).map (fun j=>namedRow other (base+(j+1))))
    constructor
    · intro f hf hh
      have h := hΓ f hf _ hh
      change base+1≤base at h
      omega
    · have he : (fun j=>namedRow other (base+(j+1))) = fun j=>namedRow other ((base+1)+j) := by
        funext j; congr 1; omega
      rw [he]
      apply ih
      intro f hf X hX
      rcases List.mem_append.mp hf with h|h
      · have := hΓ f h X hX; omega
      · have he : f=rowSpec (namedRow other base) := by simpa using h
        subst f
        exact namedRowBound other base X hX

theorem namedBankFresh (other : PR 2) (n : Nat) : BankFresh [] (namedBank other n) := by
  simpa [namedBank] using namedBankFreshGen other 0 n [] (by simp)

theorem namedBankDerives (other : PR 2) (n : Nat) :
    L2Logic.Pi11CA0.Derives (existsBank (namedBank other n) (allRows (namedBank other n))) :=
  finiteBankDerives _ (namedBankFresh other n)

#print axioms namedBankDerives
#print axioms closureLeaf
#print axioms leastnessLeaf
end ParameterFreeReaders.ObjectID.Named
