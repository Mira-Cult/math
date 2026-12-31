import PALogic.QuantifiedContext

/-! A literal first-order stopping derivation in the published PA
Hilbert calculus. The primitive recursive functions can be represented
by arithmetic graph formulas. Local graph obligations are stated as
actual original-calculus derivations, with explicit substitution and
freshness obligations. No model completeness or standard-model
soundness is used. -/
set_option autoImplicit false
set_option warningAsError true
namespace PALogic.Stopping
open Spec.PA
open PALogic.Context

structure Data where
  a : Nat
  b : Nat
  n : Nat
  descend : Form
  graphA : Form
  graphB : Form
  domainA : Form
  domainB : Form
  below : Form

namespace Data

def descent (d : Data) : Form := .all d.n d.descend
def avoidA (d : Data) : Form := .all d.n (.neg d.graphA)
def avoidB (d : Data) : Form := .all d.n (.neg d.graphB)
def smaller (d : Data) : Form :=
  .all d.b (.imp d.domainB (.imp d.below d.avoidB))
def progressive (d : Data) : Form :=
  .all d.a (.imp d.domainA (.imp d.smaller d.avoidA))
def throughout (d : Data) : Form :=
  .all d.a (.imp d.domainA d.avoidA)
def inductionAx (d : Data) : Form := .imp d.progressive d.throughout
def nextGraph (d : Data) : Form := d.graphB.subst d.n (.succ (.var d.n))
def next (d : Data) : Form := .and d.domainB (.and d.below d.nextGraph)
def initial (d : Data) : Form := .and d.domainA (d.graphA.subst d.n .zero)
def stop (d : Data) : Form := .ex d.n (.neg d.descend)

/-- The exact ordinary domain-restricted TI formula, using the original
capture-avoiding syntactic substitution on the given property. -/
def canonicalTI (d : Data) : Form :=
  .imp (.all d.a (.imp d.domainA (.imp
    (.all d.b (.imp (d.domainA.subst d.a (.var d.b)) (.imp d.below
      (d.avoidA.subst d.a (.var d.b))))) d.avoidA))) d.throughout

theorem canonicalTI_eq (d : Data)
    (hd : d.domainA.subst d.a (.var d.b)=d.domainB)
    (hv : d.avoidA.subst d.a (.var d.b)=d.avoidB) :
    d.canonicalTI = d.inductionAx := by
  simp [canonicalTI,inductionAx,progressive,smaller,hd,hv]

/-- Local graph facts and syntax checks. The first premise asserts the
actual next-state witness under continuing descent; the second the
existence of the initial point. Neither asserts progress, induction,
stopping, or the desired totality. -/
structure Obligations (d : Data) : Prop where
  step : Derives (.imp d.descent (.imp d.graphA (.ex d.b d.next)))
  start : Derives (.ex d.a d.initial)
  nextSafe : SafeSubst d.n (.succ (.var d.n)) (.neg d.graphB)
  zeroSafe : SafeSubst d.n .zero (.neg d.graphA)
  bFresh : ∀ f∈[d.inductionAx,d.descent,d.domainA,d.smaller,d.graphA], d.b∉f.freeVars
  nFresh : ∀ f∈[d.inductionAx,d.descent,d.domainA,d.smaller], d.n∉f.freeVars
  aFresh : ∀ f∈[d.inductionAx,d.descent], d.a∉f.freeVars
  stopFresh : ∀ f∈[d.inductionAx,.all d.n (.neg (.neg d.descend))], d.n∉f.freeVars

theorem underDescent (d : Data) (h : d.Obligations) :
    D [d.inductionAx,d.descent] d.progressive := by
  let Γ := [d.inductionAx,d.descent,d.domainA,d.smaller]
  let Δ := Γ++[d.graphA]
  have existsNext : D Δ (.ex d.b d.next) :=
    mp (mp (lift _ h.step) (hyp (by simp [Δ,Γ]))) (hyp (by simp [Δ]))
  have noNext : D (Δ++[d.next]) Form.bot := by
    have next : D (Δ++[d.next]) d.next := hyp (by simp)
    have smaller : D (Δ++[d.next]) d.smaller := hyp (by simp [Δ,Γ])
    have belowAll : D (Δ++[d.next]) (.imp d.domainB (.imp d.below d.avoidB)) :=
      elimAllSelf smaller
    have avoidB := mp (mp belowAll (andL next)) (andL (andR next))
    have noB : D (Δ++[d.next]) (.neg d.nextGraph) := by
      exact elimAll avoidB (.succ (.var d.n)) h.nextSafe
    exact conflict (andR (andR next)) noB
  have noB : D Δ (.all d.b (.neg d.next)) := gen (negIntro noNext)
    (by intro f hf; apply h.bFresh f; simpa [Δ,Γ] using hf)
  have bot : D Δ Form.bot := conflict noB existsNext
  have avoid : D Γ d.avoidA := gen (negIntro bot) (by
    intro f hf; exact h.nFresh f hf)
  have inner : D [d.inductionAx,d.descent,d.domainA] (.imp d.smaller d.avoidA) :=
    introImp avoid
  have outer : D [d.inductionAx,d.descent] (.imp d.domainA (.imp d.smaller d.avoidA)) :=
    introImp inner
  exact gen outer h.aFresh

theorem excludesDescent (d : Data) (h : d.Obligations) :
    D [d.inductionAx] (.neg d.descent) := by
  apply negIntro
  let Γ := [d.inductionAx,d.descent]
  have everywhere : D Γ d.throughout := mp (hyp (p:=d.inductionAx) (by simp [Γ])) (underDescent d h)
  have avoidAtInitial : D (Γ++[d.initial]) d.avoidA :=
    mp (elimAllSelf (weaken everywhere (fun a ha => List.mem_append_left _ ha)))
      (andL (hyp (p:=d.initial) (by simp)))
  have avoidZero : D (Γ++[d.initial]) (.neg (d.graphA.subst d.n .zero)) :=
    elimAll avoidAtInitial .zero h.zeroSafe
  have contradiction : D (Γ++[d.initial]) Form.bot :=
    conflict (andR (hyp (p:=d.initial) (by simp))) avoidZero
  have noInitial : D Γ (.all d.a (.neg d.initial)) := gen (negIntro contradiction) h.aFresh
  exact conflict noInitial (lift _ h.start)

theorem literalStopping (d : Data) (h : d.Obligations) :
    Derives (.imp d.inductionAx d.stop) := by
  let Q := Form.all d.n (.neg (.neg d.descend))
  have allDesc : D [d.inductionAx,Q] d.descent :=
    gen (clearDouble (elimAllSelf (x:=d.n) (hyp (p:=Q) (by simp)))) h.stopFresh
  have noDesc : D [d.inductionAx,Q] (.neg d.descent) :=
    weaken (excludesDescent d h) (by intro f hf; simp_all)
  exact negIntro (Γ:=[d.inductionAx]) (p:=Q) (conflict allDesc noDesc)

/-- If the actual base derivation supplies every local descent step for
a contradiction code, the same TI instance excludes that code.
The code variable remains free, hence universally generalizable. -/
theorem literalConsistency (d : Data) (h : d.Obligations) (bad : Form)
    (steps : Derives (.imp bad d.descend))
    (fresh : ∀ f∈[d.inductionAx,bad], d.n∉f.freeVars) :
    Derives (.imp d.inductionAx (.neg bad)) := by
  have desc : D [d.inductionAx,bad] d.descent :=
    gen (mp (lift _ steps) (hyp (by simp))) fresh
  have noDesc : D [d.inductionAx,bad] (.neg d.descent) :=
    weaken (excludesDescent d h) (by intro f hf; simp_all)
  exact negIntro (Γ:=[d.inductionAx]) (p:=bad) (conflict desc noDesc)

/-- The goal is the usual first-order witness-existence formula. A checked
base-level readout implication supplies it on every stopped computation.
Its stage variable must be fresh in the goal. -/
theorem literalWitness (d : Data) (h : d.Obligations) (goal : Form)
    (readout : Derives (.imp (.neg d.descend) goal))
    (fresh : ∀ f∈[d.inductionAx,.neg goal], d.n∉f.freeVars) :
    Derives (.imp d.inductionAx goal) := by
  have noGoal : D [d.inductionAx,.neg goal] (.neg goal) := hyp (by simp)
  have step : D [d.inductionAx,.neg goal] d.descend :=
    clearDouble (mp (lift _ (PAControls.contrapos readout)) noGoal)
  have desc : D [d.inductionAx,.neg goal] d.descent := gen step fresh
  have noDesc : D [d.inductionAx,.neg goal] (.neg d.descent) :=
    weaken (excludesDescent d h) (by intro f hf; simp_all)
  exact clearDouble (negIntro (Γ:=[d.inductionAx]) (p:=.neg goal) (conflict desc noDesc))

theorem literalCanonicalStopping (d : Data) (h : d.Obligations)
    (hd : d.domainA.subst d.a (.var d.b)=d.domainB)
    (hv : d.avoidA.subst d.a (.var d.b)=d.avoidB) :
    Derives (.imp d.canonicalTI d.stop) := by
  rw [canonicalTI_eq d hd hv]
  exact literalStopping d h

#print axioms literalCanonicalStopping
#print axioms literalConsistency
#print axioms literalWitness
#print axioms underDescent
#print axioms excludesDescent
#print axioms literalStopping
end Data
end PALogic.Stopping
