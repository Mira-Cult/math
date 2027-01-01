import WidthZeroTraceCost
set_option autoImplicit false
namespace OrdinalAnalysisAdapters.WidthZero
open OrdinalAnalysis OrdinalAnalysis.Operational
open Aperture.Graded NativeQuery.ClockFiniteLower

theorem observeHeight (x : V) (h : NoGate x) :
    HeightLe (clock 0 0) 1 (.run x [.observe]) := by
  intro a
  simp only [step,clock]
  cases e : atom (wrap 0 x) with
  | none => trivial
  | some v =>
    obtain ⟨b,i,u⟩:=v
    cases b <;> cases i <;> try trivial
    cases u <;> try trivial
    rename_i f
    exact False.elim (wrapNoGate x 0 h 0 0 f e)

theorem buildHeight (p : Nat) (x : V) (l : List V) (k : List I)
    (hp : ∀ y∈l,NoGate y) (n : Nat)
    (post : ∀ y,NoGate y→HeightLe (clock 0 0) n (.run y k)) :
    HeightLe (clock 0 0) (max (n+1) (3*p+2)) (.run x (.build p l::k)) := by
  induction p generalizing x k n with
  | zero =>
    have hh : HeightLe (clock 0 0) (n+1) (.run x (.build 0 l::k)) := by
      intro a
      simp only [step,clock,pick]
      cases e : l[a%l.length]? with
      | none => change HeightLe (clock 0 0) n .blocked; cases n <;> trivial
      | some y => exact post y (hp y (List.mem_of_getElem? e))
    exact heightMono hh (le_max_left _ _)
  | succ p ih =>
    let B := max (n+1) (3*(p+1)+2)
    have hB : 0<B := by dsimp [B]; omega
    have hBeq : B=(B-1)+1 := by omega
    change HeightLe (clock 0 0) B _
    rw [hBeq]
    intro a
    simp only [step,clock]
    rcases show a%5=0 ∨ a%5=1 ∨ a%5=2 ∨ a%5=3 ∨ a%5=4 by omega with e|e|e|e|e <;> rw [e]
    · simp only [pick]
      cases e' : l[a/5%l.length]? with
      | none => change HeightLe (clock 0 0) (B-1) .blocked; generalize B-1=m; cases m <;> trivial
      | some y => exact heightMono (post y (hp y (List.mem_of_getElem? e'))) (by dsimp [B]; omega)
    · exact heightMono (post _ (wrapNoGate _ _ (by intro _ _ _ h; contradiction))) (by dsimp [B]; omega)
    · have hp1 : ∀ y, NoGate y → HeightLe (clock 0 0) (3*p+3) (.run y (.second p l::k)) := by
        intro y _
        change ∀ a, HeightLe (clock 0 0) (3*p+2) (step (clock 0 0) y k a (.second p l))
        intro a
        simp only [step,clock]
        have hpost : ∀ z,NoGate z → HeightLe (clock 0 0) 1 (.run z (.call (wrap 0 y)::k)) :=
          fun _ _ _=>trivial
        have h := ih y (.call (wrap 0 y)::k) 1 hpost
        exact heightMono h (by omega)
      have h := ih x (.second p l::k) (3*p+3) hp1
      exact heightMono h (by dsimp [B]; omega)
    · have hpost : ∀ y,NoGate y → HeightLe (clock 0 0) 2 (.run y (.unseal::.wire 0 0 false::k)) :=
        fun _ _ _ _=>trivial
      have h := ih x (.unseal::.wire 0 0 false::k) 2 hpost
      exact heightMono h (by dsimp [B]; omega)
    · have hpost : ∀ y,NoGate y → HeightLe (clock 0 0) 2 (.run y (.unseal::.transport 0 (gap 1) true::k)) :=
        fun _ _ _ _=>trivial
      have h := ih x (.unseal::.transport 0 (gap 1) true::k) 2 hpost
      exact heightMono h (by dsimp [B]; omega)

def formulaBound (p : Nat) := 3*p+2

theorem formulaHeight (p : Nat) :
    HeightLe (clock 0 0) (formulaBound p) (afterLaunch p) := by
  change HeightLe (clock 0 0) (3*p+2) (.run .dot [.build p [wrap 0 .dot],.observe])
  have h := buildHeight p .dot [wrap 0 .dot] [.observe]
    (by intro y hy; obtain rfl:=List.mem_singleton.mp hy
        exact wrapNoGate _ _ (by intro _ _ _ e; simp [atom] at e))
    1 (fun y hy=>observeHeight y hy)
  exact heightMono h (by omega)

/-- Nonzero build allowance has a legal blocking history of exactly
3p+2 physical moves in every nonempty pool, regardless of suffix. -/
def blockedWord : Nat → Word
 | 0 => []
 | 1 => [2,0,0,0,0]
 | n+2 => [2,0,0]++blockedWord (n+1)

theorem blockedWordLength (p : Nat) (h : 0<p) : (blockedWord p).length=formulaBound p := by
 induction p with
 | zero => omega
 | succ p ih =>
   cases p with
   | zero => rfl
   | succ p =>
     simp only [blockedWord,List.length_append,List.length_cons,List.length_nil]
     rw [ih (by omega)]; unfold formulaBound; omega

theorem blockedWordRun (p : Nat) (h : 0<p) (x y : V) (ys : List V) (k : List I) :
    run (.run x (.build p (y::ys)::k)) (blockedWord p)=some .blocked := by
 induction p generalizing x k with
 | zero => omega
 | succ p ih =>
   cases p with
   | zero => rfl
   | succ p =>
     simp only [blockedWord,List.cons_append,List.nil_append]
     change run (.run y (.build (p+1) (y::ys)::.call (wrap 0 y)::k)) (blockedWord (p+1))=some .blocked
     exact ih (by omega) _ _

def maximizingWord (p : Nat) : Word := if p=0 then [0,0] else blockedWord p

theorem maximizingLength (p : Nat) :
    (maximizingWord p).length=formulaBound p := by
  by_cases h : p=0
  · subst p; rfl
  · simp [maximizingWord,h,blockedWordLength p (Nat.pos_of_ne_zero h)]

theorem maximizingLegal (p : Nat) : admitted p (maximizingWord p) := by
  by_cases h : p=0
  · subst p; rfl
  · unfold admitted maximizingWord
    rw [ite_eq_right h]
    change (run (.run .dot [.build p [wrap 0 .dot],.observe]) (blockedWord p)).isSome=true
    rw [blockedWordRun p (Nat.pos_of_ne_zero h) .dot (wrap 0 .dot) [] [.observe]]
    rfl

theorem exactBoundFormula (p : Nat) : exactBound p=formulaBound p := by
  apply Nat.le_antisymm
  · obtain ⟨w,hw,hlen⟩:=costAttained p
    exact hlen ▸ runHeight (formulaHeight p) hw
  · have h := costUpper p _ (maximizingLegal p)
    rw [maximizingLength] at h
    exact h

theorem formulaHistoryUpper :
    Capability.Resource.HistoryCostUpper admitted List.length formulaBound :=
  fun p _w hw=>runHeight (formulaHeight p) hw
theorem formulaHistoryAttained :
    Capability.Resource.HistoryCostAttained admitted List.length formulaBound :=
  fun p=>⟨maximizingWord p,maximizingLegal p,maximizingLength p⟩
theorem formulaTraceUpper :
    Capability.Resource.TraceCostUpper target List.length traceAdmitted formulaBound := by
  intro p x ls y ht hx
  have h := traceUpper p x ls y ht hx
  rwa [exactBoundFormula] at h

theorem formulaTraceAttained :
    Capability.Resource.TraceCostAttained target List.length traceAdmitted formulaBound := by
  intro p
  obtain ⟨x,ls,y,ht,hx,hl⟩:=traceAttained p
  exact ⟨x,ls,y,ht,hx,hl.trans (exactBoundFormula p)⟩

/-- The effective version of the exact same fixed-launch protocol;
the bound is the literal numerical function 3*p+2. -/
def formulaHistoryProfile : Adapters.Profile
    ⟨"Z_2", "grade-zero width-zero histories (explicit fixed-launch bound)", none⟩ (HistoryCostProfile Nat) :=
  ⟨⟨admitted,List.length,formulaBound⟩⟩

def formulaTraceProfile : Adapters.Profile
    ⟨"Z_2", "grade-zero width-zero physical protocol (explicit fixed-launch bound)", none⟩ TraceCostProfile :=
  ⟨⟨target,List.length,traceAdmitted,formulaBound⟩⟩

scoped instance formulaProvidesHistoryUpper : Adapters.Provides formulaHistoryProfile HistoryUpperDictionary :=
  Adapters.provide _ _ formulaHistoryUpper
scoped instance formulaProvidesHistoryAttained : Adapters.Provides formulaHistoryProfile HistoryAttainedDictionary :=
  Adapters.provide _ _ formulaHistoryAttained
scoped instance formulaProvidesTraceUpper : Adapters.Provides formulaTraceProfile TraceUpperDictionary :=
  Adapters.provide _ _ formulaTraceUpper
scoped instance formulaProvidesTraceAttained : Adapters.Provides formulaTraceProfile TraceAttainedDictionary :=
  Adapters.provide _ _ formulaTraceAttained

open scoped OrdinalAnalysisAdapters.WidthZero in
example : Adapters.Provides formulaTraceProfile TraceUpperDictionary := inferInstance
open scoped OrdinalAnalysisAdapters.WidthZero in
example : Adapters.Provides formulaTraceProfile TraceAttainedDictionary := inferInstance
open scoped OrdinalAnalysisAdapters.WidthZero in
example : Adapters.Provides formulaHistoryProfile HistoryUpperDictionary := inferInstance
open scoped OrdinalAnalysisAdapters.WidthZero in
example : Adapters.Provides formulaHistoryProfile HistoryAttainedDictionary := inferInstance

#print axioms formulaProvidesHistoryUpper
#print axioms formulaProvidesHistoryAttained
#print axioms formulaProvidesTraceUpper
#print axioms formulaProvidesTraceAttained
#print axioms buildHeight
#print axioms formulaHeight
#print axioms maximizingLegal
#print axioms exactBoundFormula
end OrdinalAnalysisAdapters.WidthZero
