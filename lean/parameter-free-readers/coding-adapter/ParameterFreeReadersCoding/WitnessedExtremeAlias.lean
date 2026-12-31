import ParameterFreeReadersCoding.WitnessedAliasRules
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open ParameterFreeReaders Aperture.Bridge
open _root_.ParameterFreeReaders.Buchholz.ID.Candidates.ND
  (Derives hyp weaken theoremIn andLeft andRight orLeft orRight orElim existsElim allElim contradiction)
variable {B : Bank}

def extremePoly : NamedTy := .all (.var 0)

/-- For this nonvacuously polymorphic type, the empty interpretation
of the bound variable is the worst interpretation. Membership means
a polymorphic value can safely open at every continuation. -/
def extremePred (s : RuntimeSymbols) : Formula :=
  .conj (.arith s.poly [.var 0] true) (.all (openOK s (.var 1) (.var 0)))

def truePred : Formula := .arith eqSymbol [.num 0,.num 0] true
def falsePred : Formula := truePred.neg
def extremeWitness : WitnessData := .poly falsePred truePred .dummy

theorem extremeShift (s : RuntimeSymbols) : shiftPred (extremePred s)=extremePred s := by
  unfold shiftPred paramSubst extremePred
  simp only [Formula.subst,List.map_cons,List.map_nil,openOK_subst]
  rfl

theorem extremeRead (s : RuntimeSymbols) (v : NTerm) :
    read (extremePred s) v=.conj (.arith s.poly [v] true)
      (.all (openOK s (v.rename Nat.succ) (.var 0))) := by
  simp only [read,inst,extremePred,Formula.subst,List.map_cons,List.map_nil,openOK_subst]
  rfl

theorem truePredRead (v : NTerm) : read truePred v=truePred := rfl

/-- Actual finite arithmetic witness proof for the extreme negative
candidate. The witness has empty type-assignment and unrestricted
stack fields. No analytic row or extra induction principle needed. -/
def extremeCompleteCore (history : PR 2) (p : PR 3) (s : RuntimeSymbols) (names ρ : Nat→Formula) (v : NTerm) :
    Derives B (runtimeTruth history p) [(read (extremePred s) v).neg]
      (structuredBad s extremePoly names ρ v extremeWitness) := by
  rw [extremeRead]
  simp only [Formula.neg]
  let F := (openOK s (v.rename Nat.succ) (.var 0)).neg
  let P := Formula.disj (.arith s.poly [v] false) (.ex F)
  change Derives B (runtimeTruth history p) [P] (structuredBad s extremePoly names ρ v extremeWitness)
  apply orElim (hyp List.mem_cons_self : Derives B (runtimeTruth history p) [P] P)
  · unfold extremePoly extremeWitness
    rw [structuredPoly]
    exact orLeft (hyp List.mem_cons_self)
  · apply existsElim (hyp List.mem_cons_self : Derives B (runtimeTruth history p) (.ex F::[P]) (.ex F))
    rw [Formula.rename_as_subst,structuredBadNumSubst _ extremePoly (by trivial)]
    let N:=shiftPred ∘ names
    let R:=shiftPred ∘ ρ
    let v':=v.rename Nat.succ
    let Δ:=F::(.ex F::[P]).map (Formula.rename Nat.succ)
    change Derives B (runtimeTruth history p) Δ (structuredBad s extremePoly N R v' extremeWitness)
    have hOpen : Derives B (runtimeTruth history p) Δ (openOK s v' (.var 0)).neg := hyp List.mem_cons_self
    have hTrue : Derives B (runtimeTruth history p) Δ (read truePred (.var 0)) :=
      theoremIn (.arithmetic eqSymbol [.num 0,.num 0] true (fun env=>(truthEq _ _ _ _).mpr rfl))
    have hGood : Derives B (runtimeTruth history p) Δ
      (structuredGood s (.var 0) N (extendAssignment falsePred R) (.var 0) .dummy) := by
      apply structuredGoodIntro
      apply orLeft
      change Derives B (runtimeTruth history p) (Δ.map (Formula.rename Nat.succ)) truePred
      exact theoremIn (.arithmetic eqSymbol [.num 0,.num 0] true (fun env=>(truthEq _ _ _ _).mpr rfl))
    exact polyWitnessIntro s (.var 0) (by trivial) N R v' (.var 0) falsePred truePred .dummy Δ hTrue hGood hOpen

def extremeSoundCore (history : PR 2) (p : PR 3) (s : RuntimeSymbols) (names ρ : Nat→Formula)
    (v : NTerm) (W : WitnessData) (Q : Formula) :
    Derives B (runtimeTruth history p) [read (extremePred s) v,structuredBad s extremePoly names ρ v W] Q := by
  let P := read (extremePred s) v
  change Derives B (runtimeTruth history p) [P,structuredBad s extremePoly names ρ v W] Q
  cases W with
  | dummy | arr _ _ _=>
    change Derives B (runtimeTruth history p) [P,.arith s.poly [v] false] Q
    have hP : Derives B (runtimeTruth history p) [P,.arith s.poly [v] false] P := hyp List.mem_cons_self
    have hp : Derives B (runtimeTruth history p) [P,.arith s.poly [v] false] (.arith s.poly [v] true) := by
      have h : Derives B (runtimeTruth history p) [P,.arith s.poly [v] false]
        (Formula.conj (.arith s.poly [v] true) (.all (openOK s (v.rename Nat.succ) (.var 0)))) := by
        rw [←extremeRead]; exact hP
      exact andLeft h
    exact contradiction hp (hyp (List.mem_cons_of_mem _ List.mem_cons_self))
  | poly U K W=>
    rw [extremePoly,structuredPoly]
    let F := polyFailureBody s (.var 0) names ρ v U K W
    let Bad:=Formula.disj (.arith s.poly [v] false) (.ex F)
    let Γ:=[P,Bad]
    change Derives B (runtimeTruth history p) Γ Q
    apply orElim (hyp (List.mem_cons_of_mem _ List.mem_cons_self) : Derives B (runtimeTruth history p) Γ Bad)
    · let Δ := .arith s.poly [v] false::Γ
      have hP : Derives B (runtimeTruth history p) Δ P := hyp (List.mem_cons_of_mem _ List.mem_cons_self)
      have hp : Derives B (runtimeTruth history p) Δ (.arith s.poly [v] true) := by
        change Derives B (runtimeTruth history p) Δ (Formula.arith s.poly [v] true)
        have h : Derives B (runtimeTruth history p) Δ (Formula.conj (.arith s.poly [v] true) (.all (openOK s (v.rename Nat.succ) (.var 0)))) := by
          rw [←extremeRead]; exact hP
        exact andLeft h
      exact contradiction hp (hyp List.mem_cons_self)
    · apply existsElim (hyp List.mem_cons_self : Derives B (runtimeTruth history p) (.ex F::Γ) (.ex F))
      let Δ := F::(.ex F::Γ).map (Formula.rename Nat.succ)
      have hF : Derives B (runtimeTruth history p) Δ F := hyp List.mem_cons_self
      have hBad : Derives B (runtimeTruth history p) Δ (openOK s (v.rename Nat.succ) (.var 0)).neg := andRight (andRight hF)
      have hP : Derives B (runtimeTruth history p) Δ (P.rename Nat.succ) := by
        apply hyp
        apply List.mem_cons_of_mem
        apply List.mem_map.mpr
        exact ⟨P,by simp [Γ],rfl⟩
      have er : P.rename Nat.succ=read (extremePred s) (v.rename Nat.succ) := by
        unfold P
        rw [Formula.rename_as_subst,readSubst]
        change read (shiftPred (extremePred s)) (v.rename Nat.succ)=_
        rw [extremeShift]
      rw [er] at hP
      have hP' : Derives B (runtimeTruth history p) Δ
        (Formula.conj (.arith s.poly [v.rename Nat.succ] true)
          (.all (openOK s ((v.rename Nat.succ).rename Nat.succ) (.var 0)))) := by
        rw [←extremeRead]; exact hP
      have hO := allElim (.var 0) (andRight hP')
      have e : (openOK s ((v.rename Nat.succ).rename Nat.succ) (.var 0)).at (.var 0)=
          openOK s (v.rename Nat.succ) (.var 0) := by
        rw [Formula.at,openOK_subst]
        have h (t : NTerm) : (t.rename Nat.succ).subst (argSub (.var 0))=t := by
          rw [NTerm.rename_subst]; exact NTerm.subst_var t
        rw [h]; rfl
      rw [e] at hO
      exact contradiction hO hBad

/-- This nontrivial alias has the actual finite certificate on both
sides, with no leastness premise for the alias itself. -/
def extremeAliasProof (history : PR 2) (p : PR 3) (s : RuntimeSymbols)
    (names : Nat→Formula) (i : Nat) (h : names i=extremePred s) :
    AliasWitnessProof B (runtimeTruth history p) s names i extremePoly where
  witness := extremeWitness
  complete := fun ρ=>by
    rw [h,extremeShift]
    exact extremeCompleteCore history p s (shiftPred ∘ names) (shiftPred ∘ ρ) (.var 0)
  sound := fun ρ v W Q=>by
    rw [h,extremeShift]
    exact extremeSoundCore history p s (shiftPred ∘ names) ρ v W Q

#print axioms extremeCompleteCore
#print axioms extremeSoundCore
#print axioms extremeAliasProof
end ParameterFreeReaders.Buchholz.ID.Candidates
