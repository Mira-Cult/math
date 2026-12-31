import PRALogic.Completeness
import OriginalSeedRecoder.Arithmetic.PRAHistory
import OriginalSeedRecoder.Arithmetic.GeneratedWords
import OriginalSeedRecoder.Arithmetic.AppendWords

/-! Generic object-PRA trace reduction with a numerical proper-extension
certificate. The comparator is the public literal extension-first
lexicographic comparator. All functions are actual PR descriptions,
not host functions. The scan certificate concerns prefix equality
and one extra digit, not a hypothesis of ordinal descent. -/
set_option autoImplicit false
set_option warningAsError true

namespace Aperture.PRA.TraceReduction
open Bridge Code Object

structure Protocol where
  accept : PR 1
  initial : PR 1
  next : PR 3
  invariant : PR 2
  legal : PR 2
  transition : PR 3
  history : PR 1
  length : PR 1
  digit : PR 3

namespace Protocol
variable (p : Protocol)

/-- Recurses on the stage (argument zero); the proof input is retained. -/
def config : PR 2 := .recN p.initial p.next
def word : PR 2 := Code.one p.history p.config

def yes (t : Tm) := Fm.eq t (.succ .zero)
def accepted := yes (.one p.accept (.var 0))
def good (c : Tm) := Fm.conj
  (yes (.two p.invariant (.var 0) c))
  (yes (.two p.legal (.var 0) c))
def later := Tm.three p.next (.var 2) (.var 1) (.var 0)

def startRule := Fm.imp p.accepted (p.good (.one p.initial (.var 0)))
def stepRule := Fm.imp p.accepted <| Fm.imp (p.good (.var 2)) <|
  Fm.conj (yes (.three p.transition (.var 2) (.var 1) (.var 0))) (p.good p.later)

/-- A numerical prefix certificate: when the common prefix has been
scanned, the new word has just the designated extra digit and the
old word has ended. Natural-number code bounds justify the bounded
literal comparator's scan fuel. -/
def pairTerm (x y : Tm) : Tm := .two (Code.pair (.proj 0) (.proj 1)) x y
def earlierWord := Tm.one p.history (.var 2)
def laterWord := Tm.one p.history p.later
def count := Tm.one p.length p.earlierWord
def extra := Tm.three p.digit (.var 2) (.var 1) (.var 0)
def prefixRule := Fm.imp p.accepted <| Fm.imp (p.good (.var 2)) <|
  Fm.conj (.eq (.two (Code.iterate Code.skip) p.count
      (pairTerm p.laterWord p.earlierWord))
      (pairTerm ((pairTerm p.extra .zero).succ) .zero))
    (.eq (.two (Code.sub (.proj 0) (.proj 1)) p.count p.laterWord) .zero)

def current := Tm.two p.config (.var 1) (.var 0)
def currentWord := Tm.two p.word (.var 1) (.var 0)
def successorWord := Tm.two p.word (Tm.var 1).succ (.var 0)
def conclusion := Fm.imp p.accepted <| Fm.conj (p.good p.current) <|
  Fm.conj (yes (.three p.transition p.current (.var 1) (.var 0)))
    (yes (.two Code.compareWords p.successorWord p.currentWord))

section Model
variable {M : Type} [Ops M] [Model M]
def C (n x : M) := at2 p.config n x
def W (n x : M) := at2 p.word n x
def Good (x c : M) :=
  at2 p.invariant x c = O ∧ at2 p.legal x c = O
def Accepted (x : M) := at1 p.accept x = O
def Advance (c n x : M) := at3 p.next c n x

theorem configZero (x : M) : p.C Z x = at1 p.initial x := by
  unfold C config at2
  rw [Equations.recZ]
  rfl

theorem configSucc (n x : M) : p.C (S n) x = p.Advance (p.C n x) n x := by
  unfold C config Advance at2 at3
  rw [Equations.recS]

theorem wordEq (n x : M) : p.W n x = at1 p.history (p.C n x) := by
  unfold W word C at2
  rw [oneE]

omit [Model M] in
theorem goodRead (ν : Nat → M) (c : Tm) :
    (p.good c).holds ν ↔ p.Good (ν 0) (c.val ν) := by
  simp [good, Good, yes, Fm.holdsConj, Fm.holds, Tm.valTwo, Tm.valSucc, Tm.valZero, Tm.val, O]

omit [Model M] in
theorem acceptRead (ν : Nat → M) : p.accepted.holds ν ↔ p.Accepted (ν 0) := by
  simp [accepted, Accepted, yes,Fm.holds,Tm.valOne,Tm.valSucc,Tm.valZero,Tm.val,O]

omit [Model M] in
theorem startRead (ν : Nat → M) : p.startRule.holds ν ↔
    (p.Accepted (ν 0) → p.Good (ν 0) (at1 p.initial (ν 0))) := by
  simp only [startRule, Fm.holds, acceptRead, goodRead, Tm.valOne, Tm.val]

omit [Model M] in
theorem stepRead (ν : Nat → M) : p.stepRule.holds ν ↔
    (p.Accepted (ν 0) → p.Good (ν 0) (ν 2) →
      at3 p.transition (ν 2) (ν 1) (ν 0) = O ∧
      p.Good (ν 0) (p.Advance (ν 2) (ν 1) (ν 0))) := by
  simp only [stepRule, Fm.holds, acceptRead, goodRead, Fm.holdsConj, yes,
    Tm.valThree,Tm.valSucc,Tm.valZero,Tm.val,later,Advance,O]

theorem pairRead (ν : Nat → M) (x y : Tm) :
    (pairTerm x y).val ν = pairN (x.val ν) (y.val ν) := by
  unfold pairTerm
  rw [Tm.valTwo]
  unfold at2
  rw [pairE,Equations.proj,Equations.proj]
  rfl

theorem subAt (x y : M) : at2 (Code.sub (.proj 0) (.proj 1)) x y = x ⊖ₚ y := by
  unfold at2
  rw [subE,Equations.proj,Equations.proj]
  rfl

theorem prefixRead (ν : Nat → M) : p.prefixRule.holds ν ↔
    (p.Accepted (ν 0) → p.Good (ν 0) (ν 2) →
      let w := at1 p.history (ν 2)
      let v := at1 p.history (p.Advance (ν 2) (ν 1) (ν 0))
      let n := at1 p.length w
      let a := at3 p.digit (ν 2) (ν 1) (ν 0)
      run skip n (pairN v w) = pairN (consN a Z) Z ∧ n ≤ₚ v) := by
  simp only [prefixRule,Fm.holds,acceptRead,goodRead,Fm.holdsConj,
    Tm.valTwo,Tm.valOne,Tm.valThree,Tm.valSucc,Tm.valZero,Tm.val,pairRead,
    earlierWord,laterWord,count,extra,later,Advance,run,consN,LEq]
  rw [subAt]

omit [Model M] in
theorem concludeRead (ν : Nat → M) : p.conclusion.holds ν ↔
    (p.Accepted (ν 0) → p.Good (ν 0) (p.C (ν 1) (ν 0)) ∧
      at3 p.transition (p.C (ν 1) (ν 0)) (ν 1) (ν 0) = O ∧
      at2 compareWords (p.W (S (ν 1)) (ν 0)) (p.W (ν 1) (ν 0)) = O) := by
  simp only [conclusion,Fm.holds,acceptRead,goodRead,Fm.holdsConj,yes,current,
    successorWord,currentWord,Tm.valTwo,Tm.valThree,Tm.valSucc,Tm.valZero,Tm.val,O,C,W]

def inputs (x n c : M) : Nat → M := extend x (extend n (fun _ => c))

theorem goodAll (x : M) (h : p.Accepted x)
    (base : p.Good x (at1 p.initial x))
    (advance : ∀ n c, p.Good x c → p.Good x (p.Advance c n x)) :
    ∀ n, p.Good x (p.C n x) := by
  have _ := h
  refine Model.induction (fun n => p.Good x (p.C n x)) ?_ ?_ ?_
  · unfold Good C; pra_matrix
  · rw [configZero]; exact base
  · intro n good
    rw [configSucc]
    exact advance n _ good
end Model

/-- Literal empty-context object-PRA derivation, with actual accepted
local-rule derivations. No host soundness or well-foundedness of the
history relation is used. The result includes the legality invariant
and transition checker as well as literal strict comparison. -/
theorem byProofs
    (base : Derives plain [] p.startRule)
    (step : Derives plain [] p.stepRule)
    (extension : Derives plain [] p.prefixRule) :
    Derives plain [] p.conclusion := by
  apply complete
  intro M o m s ν _
  apply (p.concludeRead ν).mpr
  intro accepted
  have vo : Assume ν [] := fun _ h => False.elim (List.not_mem_nil h)
  have initial := (p.startRead ν).mp (sound base s ν vo) accepted
  have localStep (n c : M) (h : p.Good (ν 0) c) :
      at3 p.transition c n (ν 0) = O ∧ p.Good (ν 0) (p.Advance c n (ν 0)) :=
    (p.stepRead (inputs (ν 0) n c)).mp (sound step s _ (fun _ h => False.elim (List.not_mem_nil h))) accepted h
  have good := p.goodAll (ν 0) accepted initial (fun n c h => (localStep n c h).2) (ν 1)
  let c := p.C (ν 1) (ν 0)
  have hstep := localStep (ν 1) c good
  have cert := (p.prefixRead (inputs (ν 0) (ν 1) c)).mp
    (sound extension s _ (fun _ h => False.elim (List.not_mem_nil h))) accepted good
  refine ⟨good,hstep.1,?_⟩
  rw [wordEq,wordEq,configSucc]
  exact skipSuccess cert.1 cert.2
/-- A second exact interface when the numerical transition generator is
given in digit-enumeration form. Its literal agreement with the actual
history projection is proved independently; the general prefix scan
then needs no extra source-specific proof. -/
def agreementRule (d : PR 2) (offset : PR 1) := Fm.imp p.accepted
  (.eq p.currentWord (.two (GeneratedWords.stageWord d offset) (.var 1) (.var 0)))

theorem agreementRead {M : Type} [Ops M] (ν : Nat → M)
    (d : PR 2) (offset : PR 1) : (p.agreementRule d offset).holds ν ↔
    (p.Accepted (ν 0) → p.W (ν 1) (ν 0) =
      at2 (GeneratedWords.stageWord d offset) (ν 1) (ν 0)) := by
  simp only [agreementRule,Fm.holds,acceptRead,currentWord,Tm.valTwo,Tm.val,W]

theorem byGeneratedWords (d : PR 2) (offset : PR 1)
    (base : Derives plain [] p.startRule)
    (step : Derives plain [] p.stepRule)
    (agree : Derives plain [] (p.agreementRule d offset)) :
    Derives plain [] p.conclusion := by
  apply complete
  intro M o m s ν _
  apply (p.concludeRead ν).mpr
  intro accepted
  have vo : Assume ν [] := fun _ h => False.elim (List.not_mem_nil h)
  have initial := (p.startRead ν).mp (sound base s ν vo) accepted
  have localStep (n c : M) (h : p.Good (ν 0) c) :
      at3 p.transition c n (ν 0) = O ∧ p.Good (ν 0) (p.Advance c n (ν 0)) :=
    (p.stepRead (inputs (ν 0) n c)).mp (sound step s _ (fun _ h => False.elim (List.not_mem_nil h))) accepted h
  have good := p.goodAll (ν 0) accepted initial (fun n c h => (localStep n c h).2) (ν 1)
  have equality (n : M) : p.W n (ν 0) =
      at2 (GeneratedWords.stageWord d offset) n (ν 0) :=
    (p.agreementRead (inputs (ν 0) n Z) d offset).mp
      (sound agree s _ (fun _ h => False.elim (List.not_mem_nil h))) accepted
  refine ⟨good,(localStep (ν 1) _ good).1,?_⟩
  rw [equality,equality]
  exact GeneratedWords.compare d offset (ν 0) (ν 1)

/-- Choose the concrete representation of the article's numerical
list accumulator: reverse word plus length. Recovery uses the actual
public PR reverse function. -/
def encodedHistory (reverseCode : PR 1) : PR 1 :=
  Code.two (Code.revMap (.proj 0)) p.length reverseCode

def withReverseHistory (reverseCode : PR 1) : Protocol :=
  { p with history := p.encodedHistory reverseCode }

/-- The two explicit equations of one append; no comparison or bounded
scan condition occurs in this premise. -/
def appendRule (reverseCode : PR 1) := Fm.imp p.accepted <|
  Fm.imp (p.good (.var 2)) <|
    Fm.conj (.eq (.one p.length p.later) (Tm.one p.length (.var 2)).succ)
      (.eq (.one reverseCode p.later)
        (pairTerm p.extra (.one reverseCode (.var 2))).succ)

theorem appendRead {M : Type} [Ops M] [Model M] (ν : Nat → M)
    (r : PR 1) : (p.appendRule r).holds ν ↔
    (p.Accepted (ν 0) → p.Good (ν 0) (ν 2) →
      at1 p.length (p.Advance (ν 2) (ν 1) (ν 0)) = S (at1 p.length (ν 2)) ∧
      at1 r (p.Advance (ν 2) (ν 1) (ν 0)) =
        consN (at3 p.digit (ν 2) (ν 1) (ν 0)) (at1 r (ν 2))) := by
  simp only [appendRule,Fm.holds,acceptRead,goodRead,Fm.holdsConj,pairRead,
    Tm.valOne,Tm.valSucc,Tm.valThree,Tm.val,extra,later,Advance,consN]

theorem encodedRead {M : Type} [Ops M] [Model M] (r : PR 1) (c : M) :
    at1 (p.encodedHistory r) c =
      at2 (Code.revMap (.proj 0)) (at1 p.length c) (at1 r c) := by
  unfold encodedHistory at1
  rw [twoE]

/-- Article 7, Proposition 1, for the specified reverse-word and length
representation: the only premises are actual object-PRA proofs of
legal initial state, guarded transition/invariant preservation,
and the two equations expressing the single designated append.
No premise about comparison, prefix scan, or agreement with an external
sequence is needed. The conclusion is an object derivation, not
external truth in the standard model. -/
theorem byAppend (r : PR 1)
    (base : Derives plain [] (p.withReverseHistory r).startRule)
    (step : Derives plain [] (p.withReverseHistory r).stepRule)
    (append : Derives plain [] ((p.withReverseHistory r).appendRule r)) :
    Derives plain [] (p.withReverseHistory r).conclusion := by
  let q := p.withReverseHistory r
  change Derives plain [] q.conclusion
  apply complete
  intro M o m s ν _
  apply (q.concludeRead ν).mpr
  intro accepted
  have vo : Assume ν [] := fun _ h => False.elim (List.not_mem_nil h)
  have initial := (q.startRead ν).mp (sound base s ν vo) accepted
  have localStep (n c : M) (h : q.Good (ν 0) c) :
      at3 q.transition c n (ν 0) = O ∧ q.Good (ν 0) (q.Advance c n (ν 0)) :=
    (q.stepRead (inputs (ν 0) n c)).mp (sound step s _ (fun _ h => False.elim (List.not_mem_nil h))) accepted h
  have good := q.goodAll (ν 0) accepted initial (fun n c h => (localStep n c h).2) (ν 1)
  let c := q.C (ν 1) (ν 0)
  have eqs := (q.appendRead (inputs (ν 0) (ν 1) c) r).mp
    (sound append s _ (fun _ h => False.elim (List.not_mem_nil h))) accepted good
  refine ⟨good,(localStep (ν 1) c good).1,?_⟩
  rw [wordEq,wordEq,configSucc]
  change at2 compareWords (at1 (p.encodedHistory r) (q.Advance c (ν 1) (ν 0)))
      (at1 (p.encodedHistory r) c) = O
  rw [encodedRead,encodedRead]
  have e : at1 p.length (q.Advance c (ν 1) (ν 0)) = S (at1 p.length c) := eqs.1
  have f : at1 r (q.Advance c (ν 1) (ν 0)) =
      consN (at3 q.digit c (ν 1) (ν 0)) (at1 r c) := eqs.2
  rw [e,f]
  exact AppendWords.directDescent _ _ _

end Protocol

#print axioms Protocol.goodAll
#print axioms Protocol.byProofs
#print axioms Protocol.byGeneratedWords
#print axioms Protocol.byAppend
end Aperture.PRA.TraceReduction
