import ParameterFreeReaders.BuchholzIDProof
import ParameterFreeReaders.BuchholzSubstitution

namespace ParameterFreeReaders.Buchholz.ID

open ParameterFreeReaders.Buchholz

/-- Formula-labelled ordinary inference, with actual principal and minor
sequents. The child selector is kept separately in Exposure. -/
inductive OrdinaryRule where
  | conj (A B : Formula)
  | disj (A B : Formula) (right : Bool)
  | all (A : Formula)
  | ex (A : Formula) (t : NTerm)
  | closure (i : Nat) (t : NTerm)
  | cut (C : Formula)
  deriving Repr, DecidableEq

def OrdinaryRule.principal : OrdinaryRule → Sequent
  | .conj A B => [.conj A B]
  | .disj A B _ => [.disj A B]
  | .all A => [.all A]
  | .ex A _ => [.ex A]
  | .closure i t => [.row i t true]
  | .cut _ => []

def OrdinaryRule.minor (B : Bank) : OrdinaryRule → Nat → Sequent
  | .conj A C,n => if n=0 then [A] else [C]
  | .disj A C r,_ => [if r then C else A]
  | .all A,n => [A.at (.num n)]
  | .ex A t,_ => [A.at t]
  | .closure i t,_ => [(B.operator i).at t]
  | .cut C,n => if n=0 then [C] else [C.neg]

def OrdinaryRule.complex : OrdinaryRule → Bool
  | .cut (.conj ..) | .cut (.all ..) | .cut (.row _ _ true) => true
  | _ => false

def OrdinaryRule.cutFormula : OrdinaryRule → Formula
  | .cut C => C
  | _ => .arith 0 [] true

def OrdinaryRule.Jchoose (C : Formula) (n : Nat) : OrdinaryRule → Option Nat
  | .conj A B => if C=.conj A B then some n else none
  | .all A => if C=.all A then some n else none
  | _ => none

def OrdinaryRule.Rchoose (C : Formula) : OrdinaryRule → Option Nat
  | .disj A B r => if C.neg=.disj A B then some (if r then 1 else 0) else none
  | .ex A t => if C.neg=.ex A then some (t.eval (fun _ => 0)) else none
  | _ => none

def Formula.isArithmetic : Formula → Bool
  | .arith .. => true
  | _ => false

/-- An exposed actual head. Each high callback uses the actual syntactic
index class; the meta-level proof-witness input is supplied separately
by MajorizerLayer, not encoded in the finite proof term. -/
inductive Exposure where
  | ax (Γ : Sequent)
  | rep (q : Proof)
  | ordinary (rule : OrdinaryRule) (premise : Nat → Option Proof)
  | high (μ : Nat) (atom : Formula) (special : Proof) (eligible : Proof → Prop) (premise : Proof → Proof)

def Exposure.head : Exposure → SourceHead Proof
  | .ax _ => .axiom
  | .rep q => .repetition q
  | .ordinary _ p => .ordinary p
  | .high μ _ s E p => .high μ s E p

def Exposure.principal : Exposure → Sequent
  | .ax Γ => Γ
  | .ordinary r _ => r.principal
  | _ => []

def Exposure.Jchoose (C : Formula) (n : Nat) : Exposure → Option Nat
  | .ordinary r _ => r.Jchoose C n
  | _ => none

def Exposure.Rchoose (C : Formula) : Exposure → Option Nat
  | .ordinary (.disj A B _) _ => if C.neg=.disj A B then some 0 else none
  | .ordinary (.ex A _) _ => if C.neg=.ex A then some 0 else none
  | _ => none

def Exposure.Rinvert (C : Formula) : Exposure → Nat
  | .ordinary r _ => (r.Rchoose C).getD 0
  | _ => 0

def Exposure.principalAx (C : Formula) : Exposure → Bool
  | .ax Γ =>
    match C with
    | .row _ _ true => Γ.contains C.neg && Γ.contains C
    | _ => false
  | _ => false

def Exposure.complex : Exposure → Bool
  | .ordinary r _ => r.complex
  | _ => false

def Exposure.cutFormula : Exposure → Formula
  | .ordinary r _ => r.cutFormula
  | _ => .arith 0 [] true

/-- Ordinary finite identity proof, by structural formula recursion.
The quantifier case stores the eigenvariable proof literally. -/
def Proof.identity : Formula → Proof
  | .arith s args pos => .ax [.arith s args pos,.arith s args (!pos)]
  | .row i t pos => .ax [.row i t pos,.row i t (!pos)]
  | .conj A B =>
    .conj A B
      (.disj A.neg B.neg false (identity A))
      (.disj A.neg B.neg true (identity B))
  | .disj A B =>
    .conj A.neg B.neg
      (.disj A B false (identity A))
      (.disj A B true (identity B))
  | .all A => .all A (.ex A.neg.shiftParams (.var 0) (identity A))
  | .ex A => .all A.neg (.ex A.shiftParams (.var 0) (identity A))

def Proof.inductionProof (F : Formula) : Nat → Proof
  | 0 => Proof.identity (F.at (.num 0))
  | n+1 =>
    .ex (match F.inductionFailure with | .ex a => a | a => a) (.num n)
      (.conj (F.at (.num n)) (F.at (.num (n+1))).neg
        (inductionProof F n) (Proof.identity (F.at (.num (n+1)))))

def Exposure.mapTerms (f : Proof → Proof) : Exposure → Exposure
  | .ax Γ => .ax Γ
  | .rep q => .rep (f q)
  | .ordinary r p => .ordinary r (fun n => (p n).map f)
  | .high μ atom s E p => .high μ atom (f s) E (fun q => f (p q))

def Exposure.invert (C : Formula) (n : Nat) (e : Exposure) : Exposure :=
  match e with
  | .ax Γ => .ax (Γ.remove [C])
  | .ordinary r p =>
    match (r.Jchoose C n).bind p with
    | some q => .rep (.J C n q)
    | none => e.mapTerms (.J C n)
  | _ => e.mapTerms (.J C n)

/-- Orient every generated cut to the conjunctive/positive side.
Arithmetic literals keep their original orientation. -/
def Formula.swapCut : Formula → Bool
  | .disj .. | .ex .. | .row _ _ false => true
  | _ => false

def Formula.orientCut (C : Formula) : Formula := if C.swapCut then C.neg else C

theorem Formula.orientCutRank (C : Formula) : C.orientCut.rank=C.rank := by
  unfold Formula.orientCut
  split <;> simp [Formula.rank_neg]

def Exposure.Rswap (C : Formula) (e : Exposure) : Bool :=
  (C.conjunct (e.Rinvert C)).swapCut

def Exposure.reduce (C : Formula) (x : Proof) (e : Exposure) : Exposure :=
  match e with
  | .ax Γ => if e.principalAx C then .rep x else .ax (Γ.remove [C.neg])
  | .ordinary _ p =>
    match (e.Rchoose C).bind p with
    | some q =>
      let k := e.Rinvert C
      .ordinary (.cut (C.conjunct k).orientCut) (orientedChildren (C.conjunct k).swapCut (.J C k x) (.R C x q))
    | none => e.mapTerms (.R C x)
  | _ => e.mapTerms (.R C x)

def Exposure.degreeReduce (e : Exposure) : Exposure :=
  if e.complex then
    match e with
    | .ordinary r p =>
      match p 0,p 1 with
      | some x,some y => .rep (.R r.cutFormula (.E x) (.E y))
      | _,_ => e.mapTerms .E
    | _ => e.mapTerms .E
  else e.mapTerms .E

def Exposure.collapse (σ : Nat) (e : Exposure) : Exposure :=
  match e with
  | .high μ atom s E p =>
    if μ<σ then .high μ atom (.D σ s) E (fun q=>.D σ (p q))
    else .rep (.D σ (p (.D μ s)))
  | _ => e.mapTerms (.D σ)

structure ReplaceContext where
  i : Nat
  F : Formula
  selected : Sequent

def ReplaceContext.extend (c : ReplaceContext) (Δ : Sequent) : ReplaceContext :=
  {c with selected := c.selected ++ Δ}

def ReplaceContext.wrap (c : ReplaceContext) (h : Proof) : Proof :=
  .S c.i c.F c.selected h

def OrdinaryRule.selected (c : ReplaceContext) (r : OrdinaryRule) : Bool :=
  r.principal.any fun p => c.selected.contains p

def OrdinaryRule.principalClosure (c : ReplaceContext) : OrdinaryRule → Bool
  | .closure i t => (i==c.i) && c.selected.contains (.row i t true)
  | _ => false

def OrdinaryRule.childContext (B : Bank) (c : ReplaceContext) (r : OrdinaryRule) (n : Nat) :
    ReplaceContext :=
  if r.selected c then c.extend (r.minor B n) else c

def OrdinaryRule.replace (c : ReplaceContext) (r : OrdinaryRule) : OrdinaryRule :=
  if r.selected c then
    match r with
    | .conj A B => .conj (A.replace c.i c.F) (B.replace c.i c.F)
    | .disj A B right => .disj (A.replace c.i c.F) (B.replace c.i c.F) right
    | .all A => .all (A.replace c.i c.F.shiftParams)
    | .ex A t => .ex (A.replace c.i c.F.shiftParams) t
    | _ => r
  else r

def Exposure.childContext (B : Bank) (c : ReplaceContext) (e : Exposure) (n : Nat) :
    ReplaceContext :=
  match e with
  | .ordinary r _ => r.childContext B c n
  | _ => c

def Exposure.principalClosure (c : ReplaceContext) : Exposure → Bool
  | .ordinary r _ => r.principalClosure c
  | _ => false

def Exposure.identityFormula (c : ReplaceContext) (e : Exposure) : Formula :=
  match e with
  | .ordinary (.closure _ t) _ => c.F.at t
  | _ => .arith 0 [] true

def Exposure.closureConj (B : Bank) (c : ReplaceContext) (e : Exposure)
    (x y : Proof) : Proof :=
  match e with
  | .ordinary (.closure i t) _ =>
    .conj (((B.operator i).replace i c.F.shiftParams).at t) (c.F.at t).neg x y
  | _ => .conj (.arith 0 [] true) (.arith 0 [] true) x y

def Exposure.substitute (B : Bank) (c : ReplaceContext) (e : Exposure) : Exposure :=
  match e with
  | .ax Γ => .ax (Γ.selectedReplace c.selected c.i c.F)
  | .ordinary r p =>
    if r.principalClosure c then
      match r,p 0 with
      | .closure i t,some q =>
        .ordinary (.ex (match B.closureFailure i c.F with | .ex A => A | A => A) t)
          (oneChild (e.closureConj B c ((r.childContext B c 0).wrap q) (Proof.identity (e.identityFormula c))))
      | _,_ =>
        .ordinary (r.replace c) (fun n => (p n).map (r.childContext B c n).wrap)
    else .ordinary (r.replace c) (fun n => (p n).map (r.childContext B c n).wrap)
  | _ => e.mapTerms c.wrap

/-- Expose the actual root inference of a finite source term. The
recursive input is structurally smaller; exposed children themselves
may be larger finite terms. -/
def Proof.expose (B : Bank) (arithTruth : Nat → List Nat → Bool) : Proof → Exposure
  | .ax Γ => .ax Γ
  | .conj A C x y => .ordinary (.conj A C) (twoChildren x y)
  | .disj A C r h => .ordinary (.disj A C r) (oneChild h)
  | .all A h => .ordinary (.all A) (fun n => some (h.subst (argSub (.num n))))
  | .ex A t h => .ordinary (.ex A t) (oneChild h)
  | .closure i t h => .ordinary (.closure i t) (oneChild h)
  | .ind F t => .rep (inductionProof F (t.eval (fun _ => 0)))
  | .least i F t =>
    .high i (.row i t true) (.ax [.row i t false,.row i t true])
      (RawIndex i) (fun q => .S i F [.row i t true] q)
  | .J C n h => (h.expose B arithTruth).invert C n
  | .R C x y =>
    if C.isArithmetic then .ordinary (.cut C) (twoChildren x y)
    else (y.expose B arithTruth).reduce C x
  | .S i F Pi h => (h.expose B arithTruth).substitute B ⟨i,F,Pi⟩
  | .E h => (h.expose B arithTruth).degreeReduce
  | .D σ h => (h.expose B arithTruth).collapse σ

def Proof.head (B : Bank) (arithTruth : Nat → List Nat → Bool) (h : Proof) : SourceHead Proof :=
  (h.expose B arithTruth).head

theorem Exposure.collapseHeadEq (e : Exposure) (σ : Nat) :
    (e.collapse σ).head=collapseHead Proof.D σ e.head := by
  cases e with
  | high μ atom s elig p =>
    by_cases h : μ<σ <;> simp [Exposure.collapse,collapseHead,Exposure.head,h]
  | ax | rep | ordinary => rfl

theorem Proof.collapseHeadEq (B : Bank) (truth : Nat → List Nat → Bool) (σ : Nat) (h : Proof) :
    (Proof.D σ h).head B truth=collapseHead Proof.D σ (h.head B truth) :=
  Exposure.collapseHeadEq _ _

theorem Exposure.mapHead (e : Exposure) (f : Proof → Proof) :
    (e.mapTerms f).head =
      match e.head with
      | .axiom => .axiom
      | .repetition q => .repetition (f q)
      | .ordinary p => .ordinary (fun n => (p n).map f)
      | .high μ special eligible p => .high μ (f special) eligible (fun q=>f (p q)) := by
  cases e <;> rfl

theorem Exposure.invertHeadEq (e : Exposure) (C : Formula) (n : Nat) :
    (e.invert C n).head=inversionHead (Proof.J C n) (e.Jchoose C n) e.head := by
  cases e with
  | ax | rep | high => rfl
  | ordinary r p =>
    cases hp : (r.Jchoose C n).bind p <;> simp [Exposure.invert,Exposure.Jchoose,Exposure.head,inversionHead,hp,Exposure.mapTerms]

theorem Exposure.reduceHeadEq (e : Exposure) (C : Formula) (x : Proof) :
    (e.reduce C x).head=reductionHead (Proof.R C) (Proof.J C) x
      (e.principalAx C) (e.Rchoose C) (e.Rinvert C) (e.Rswap C) e.head := by
  cases e with
  | ax Γ =>
    cases hp : (Exposure.ax Γ).principalAx C <;> simp [Exposure.reduce,reductionHead,Exposure.head,hp]
  | rep | high => rfl
  | ordinary r p =>
    cases hp : ((Exposure.ordinary r p).Rchoose C).bind p <;> simp [Exposure.reduce,Exposure.head,reductionHead,hp,Exposure.mapTerms,Exposure.Rswap]

theorem Exposure.degreeHeadEq (e : Exposure) :
    e.degreeReduce.head=degreeHead Proof.E (Proof.R e.cutFormula) e.complex e.head := by
  cases e with
  | ax | rep | high => rfl
  | ordinary r p =>
    by_cases h : r.complex
    · simp only [Exposure.degreeReduce,Exposure.complex,Exposure.cutFormula,h,↓reduceIte,
        Exposure.head,degreeHead]
      cases h₀ : p 0 <;> cases h₁ : p 1 <;> rfl
    · simp [Exposure.degreeReduce,Exposure.complex,h,Exposure.head,
        Exposure.mapTerms,degreeHead]

theorem Exposure.substituteHeadEq (B : Bank) (c : ReplaceContext) (e : Exposure) :
    (e.substitute B c).head=substitutionHead ReplaceContext.wrap
      (e.closureConj B c) c (e.childContext B c) (Proof.identity (e.identityFormula c))
      (e.principalClosure c) e.head := by
  cases e with
  | ax | rep | high => rfl
  | ordinary r p =>
    cases r with
    | conj | disj | all | ex | cut => rfl
    | closure i t =>
      cases hr : (OrdinaryRule.closure i t).principalClosure c <;> cases hp : p 0 <;>
        simp [Exposure.substitute,Exposure.principalClosure,Exposure.childContext,substitutionHead,Exposure.head,hr,hp]

theorem Proof.invertHeadEq (B : Bank) (truth : Nat → List Nat → Bool)
    (C : Formula) (n : Nat) (h : Proof) :
    (Proof.J C n h).head B truth=inversionHead (Proof.J C n)
      ((h.expose B truth).Jchoose C n) (h.head B truth) :=
  Exposure.invertHeadEq _ _ _

theorem Proof.reduceHeadEq (B : Bank) (truth : Nat → List Nat → Bool)
    (C : Formula) (x y : Proof) (hc : C.isArithmetic=false) :
    (Proof.R C x y).head B truth=reductionHead (Proof.R C) (Proof.J C) x
      ((y.expose B truth).principalAx C) ((y.expose B truth).Rchoose C)
      ((y.expose B truth).Rinvert C) ((y.expose B truth).Rswap C) (y.head B truth) := by
  simp only [Proof.head,Proof.expose,hc]
  exact Exposure.reduceHeadEq _ _ _

theorem Proof.degreeHeadEq (B : Bank) (truth : Nat → List Nat → Bool) (h : Proof) :
    (Proof.E h).head B truth=degreeHead Proof.E (Proof.R (h.expose B truth).cutFormula)
      (h.expose B truth).complex (h.head B truth) :=
  Exposure.degreeHeadEq _

theorem Proof.substituteHeadEq (B : Bank) (truth : Nat → List Nat → Bool)
    (c : ReplaceContext) (h : Proof) :
    (c.wrap h).head B truth=substitutionHead ReplaceContext.wrap
      ((h.expose B truth).closureConj B c) c ((h.expose B truth).childContext B c)
      (Proof.identity ((h.expose B truth).identityFormula c))
      ((h.expose B truth).principalClosure c) (h.head B truth) :=
  Exposure.substituteHeadEq _ _ _

#print axioms Proof.invertHeadEq
#print axioms Proof.reduceHeadEq
#print axioms Proof.degreeHeadEq
#print axioms Proof.substituteHeadEq
#print axioms Proof.collapseHeadEq

end ParameterFreeReaders.Buchholz.ID
