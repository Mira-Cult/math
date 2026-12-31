import ParameterFreeReaders.BuchholzNumericLegality
import ParameterFreeReaders.BuchholzIDCheckedCompiler

namespace ParameterFreeReaders.Buchholz

theorem RestrictedStep.legalCountable {t u : Term} (s : RestrictedStep t u)
    (ht : Legal t) (hc : LT t (D 1 .zero)) : Legal u ∧ LT u (D 1 .zero) := by
  obtain ⟨n,hn⟩ := countableBranchNumeric ht hc s.index s.admitted
  have ha := s.admitted
  have he := s.target
  rw [hn] at ha he
  exact ⟨he ▸ numericLegal ht n ha,trans s.strict hc⟩

theorem RestrictedPath.legalCountable {t u : Term} (p : RestrictedPath t u)
    (ht : Legal t) (hc : LT t (D 1 .zero)) : Legal u ∧ LT u (D 1 .zero) := by
  induction p with
  | same => exact ⟨ht,hc⟩
  | step s p ih =>
    obtain ⟨h₁,h₂⟩ := s.legalCountable ht hc
    exact ih h₁ h₂

theorem ActualMajorizerChild.legalCountable {H : Type} {head : H → SourceHead H}
    {a : Term} {q : H} (w : ActualMajorizerChild H head a q)
    (ha : Legal a) (hc : LT a (D 1 .zero)) :
    Legal w.b ∧ LT w.b (D 1 .zero) :=
  w.path.legalCountable ha hc

namespace ID

/-- Every state in this actual executable raw source path carries a
kernel proof of conventional ordinal legality and countable range.
No runtime legality check or assumed branch-preservation lemma remains. -/
structure LegalNormalizedState (B : Bank) (truth : Nat → List Nat → Bool) where
  raw : NormalizedState B truth
  legal : Legal raw.term
  countable : LT raw.term (D 1 .zero)

def compileLegal (B : Bank) (truth : Nat → List Nat → Bool) (ν : Nat) (hν : 0<ν)
    (h : Proof) (hi : h.initial) (hg : h.grade≤ν) : LegalNormalizedState B truth :=
  ⟨compileRaw B truth ν hν h hi hg,compileRawRootLegal B truth ν hν h hi hg,.index (by decide)⟩

structure LegalChild {B : Bank} {truth : Nat → List Nat → Bool} (s : LegalNormalizedState B truth) where
  next : LegalNormalizedState B truth
  path : RestrictedPath s.raw.term next.raw.term
  nonempty : path.indices≠[]

theorem LegalChild.strict {B : Bank} {truth : Nat → List Nat → Bool}
    {s : LegalNormalizedState B truth} (c : LegalChild s) : LT c.next.raw.term s.raw.term :=
  c.path.strictOfNonempty c.nonempty

theorem LegalNormalizedState.sourceChildren {B : Bank} {truth : Nat → List Nat → Bool}
    (s : LegalNormalizedState B truth) : HeadChildren (RawIndex 0) (s.raw.proof.head B truth) := by
  obtain ⟨q,hq⟩ := s.raw.isD0
  rw [hq]
  exact Proof.Dchildren B truth 0 q

def LegalNormalizedState.repChild {B : Bank} {truth : Nat → List Nat → Bool}
    (s : LegalNormalizedState B truth) (q : Proof)
    (he : s.raw.proof.head B truth=.repetition q) : LegalChild s :=
  let child := repetitionChild he s.raw.witness
  let hL := child.legalCountable s.legal s.countable
  let hq : RawIndex 0 q := by
    have hc := s.sourceChildren
    rw [he] at hc
    exact hc
  ⟨⟨⟨q,hq,child.b,child.witness⟩,hL.1,hL.2⟩,child.path,child.nonempty⟩

def LegalNormalizedState.ordChild {B : Bank} {truth : Nat → List Nat → Bool}
    (s : LegalNormalizedState B truth) (p : Nat → Option Proof)
    (he : s.raw.proof.head B truth=.ordinary p) (n : Nat) (q : Proof)
    (hp : p n=some q) : LegalChild s :=
  let child := ordinaryChild he n hp s.raw.witness
  let hL := child.legalCountable s.legal s.countable
  let hq : RawIndex 0 q := by
    have hc := s.sourceChildren
    rw [he] at hc
    exact hc n q hp
  ⟨⟨⟨q,hq,child.b,child.witness⟩,hL.1,hL.2⟩,child.path,child.nonempty⟩

def LegalNormalizedState.atPremise {B : Bank} {truth : Nat → List Nat → Bool}
    (s : LegalNormalizedState B truth) (p : Nat → Option Proof)
    (he : s.raw.proof.head B truth=.ordinary p) (n : Nat) :
    (v : Option Proof) → p n=v → Option (LegalChild s)
  | none,_ => none
  | some q,hp => some (s.ordChild p he n q hp)

def LegalNormalizedState.atHead {B : Bank} {truth : Nat → List Nat → Bool}
    (s : LegalNormalizedState B truth) (n : Nat) :
    (e : SourceHead Proof) → s.raw.proof.head B truth=e → Option (LegalChild s)
  | .axiom,_ => none
  | .repetition q,he => if n=0 then some (s.repChild q he) else none
  | .ordinary p,he => s.atPremise p he n (p n) rfl
  | .high ..,_ => none

def LegalNormalizedState.step {B : Bank} {truth : Nat → List Nat → Bool}
    (s : LegalNormalizedState B truth) (n : Nat) : Option (LegalChild s) :=
  s.atHead n (s.raw.proof.head B truth) rfl

/-- An actual available numerical proof-child selector. Repetition has
only selector zero, ordinary has precisely the source's present child
addresses, and axioms have none. -/
def availableAtHead (n : Nat) : SourceHead Proof → Prop
  | .axiom => False
  | .repetition _ => n=0
  | .ordinary p => ∃ q,p n=some q
  | .high .. => False

def LegalNormalizedState.available {B : Bank} {truth : Nat → List Nat → Bool}
    (s : LegalNormalizedState B truth) (n : Nat) : Prop :=
  availableAtHead n (s.raw.proof.head B truth)

/-- No legal-branch guard can fail. The executable child traversal
returns a result at every actual available numerical child. -/
theorem LegalNormalizedState.stepComplete {B : Bank} {truth : Nat → List Nat → Bool}
    (s : LegalNormalizedState B truth) (n : Nat) (h : s.available n) :
    ∃ c,s.step n=some c := by
  have aux (e : SourceHead Proof) (he : s.raw.proof.head B truth=e)
      (hh : availableAtHead n e) : ∃ c,s.atHead n e he=some c := by
    cases e with
    | «axiom» | high => contradiction
    | repetition q =>
      change n=0 at hh
      exact ⟨s.repChild q he,by simp [atHead,hh]⟩
    | ordinary p =>
      obtain ⟨q,hq⟩ := hh
      have aux (v : Option Proof) (hv : p n=v) (h : ∃ q,v=some q) :
          ∃ c,s.atPremise p he n v hv=some c := by
        cases v with
        | none => obtain ⟨q,hq⟩ := h; cases hq
        | some q => exact ⟨_,rfl⟩
      exact aux (p n) rfl ⟨q,hq⟩
  exact aux _ rfl h


def LegalNormalizedState.walk {B : Bank} {truth : Nat → List Nat → Bool}
    (s : LegalNormalizedState B truth) : List Nat → Option (LegalNormalizedState B truth)
  | [] => some s
  | n::ns =>
    match s.step n with
    | none => none
    | some child => child.next.walk ns

theorem LegalNormalizedState.walkAppend {B : Bank} {truth : Nat → List Nat → Bool}
    (s : LegalNormalizedState B truth) (xs ys : List Nat) :
    s.walk (xs++ys)=(s.walk xs).bind (fun t=>t.walk ys) := by
  induction xs generalizing s with
  | nil => rfl
  | cons n xs ih =>
    simp only [List.cons_append,walk]
    cases hs : s.step n with
    | none => rfl
    | some child => exact ih child.next

theorem LegalNormalizedState.walkExtendStrict {B : Bank} {truth : Nat → List Nat → Bool}
    {s u v : LegalNormalizedState B truth} {xs : List Nat} {n : Nat}
    (hu : s.walk xs=some u) (hv : s.walk (xs++[n])=some v) :
    Legal v.raw.term ∧ LT v.raw.term (D 1 .zero) ∧ LT v.raw.term u.raw.term := by
  refine ⟨v.legal,v.countable,?_⟩
  rw [walkAppend,hu] at hv
  cases h : u.step n with
  | none => simp [walk,h] at hv
  | some child =>
    simp [walk,h] at hv
    subst v
    exact child.strict

/-- The numerical proof-child relation is defined solely by the actual
finite source head, independently of the majorizer and label compiler. -/
def choiceAtHead (n : Nat) (q : Proof) : SourceHead Proof → Prop
  | .axiom => False
  | .repetition child => n=0 ∧ q=child
  | .ordinary p => p n=some q
  | .high .. => False

def ActualChoice (B : Bank) (truth : Nat → List Nat → Bool)
    (h : Proof) (n : Nat) (q : Proof) : Prop := choiceAtHead n q (h.head B truth)

inductive ActualPath (B : Bank) (truth : Nat → List Nat → Bool) :
    Proof → List Nat → Proof → Prop where
  | same (h : Proof) : ActualPath B truth h [] h
  | step {h q r : Proof} {n : Nat} {ns : List Nat} :
      ActualChoice B truth h n q → ActualPath B truth q ns r →
      ActualPath B truth h (n::ns) r

theorem LegalNormalizedState.stepMatches {B : Bank} {truth : Nat → List Nat → Bool}
    (s : LegalNormalizedState B truth) (n : Nat) (q : Proof)
    (hq : ActualChoice B truth s.raw.proof n q) :
    ∃ c,s.step n=some c ∧ c.next.raw.proof=q := by
  have aux (e : SourceHead Proof) (he : s.raw.proof.head B truth=e)
      (h : choiceAtHead n q e) : ∃ c,s.atHead n e he=some c ∧ c.next.raw.proof=q := by
    cases e with
    | «axiom» | high => contradiction
    | repetition child =>
      obtain ⟨hn,rfl⟩ := h
      exact ⟨s.repChild q he,by simp [atHead,hn],rfl⟩
    | ordinary p =>
      have aux (v : Option Proof) (hv : p n=v) (h : v=some q) :
          ∃ c,s.atPremise p he n v hv=some c ∧ c.next.raw.proof=q := by
        cases v with
        | none => cases h
        | some r =>
          have e : r=q := Option.some.inj h
          subst r
          exact ⟨s.ordChild p he n q hv,rfl,rfl⟩
      exact aux (p n) rfl h
  exact aux _ rfl hq

/-- Every finite path of actual numerical source proof children has
a materialized legal countable conventional label. This is a genuine
totality statement on source paths, not conditional success of a
legality guard. It does not yet identify all logical ID proof paths
with this explicit raw calculus. -/
theorem LegalNormalizedState.walkComplete {B : Bank} {truth : Nat → List Nat → Bool}
    {h q : Proof} {xs : List Nat} (path : ActualPath B truth h xs q)
    (s : LegalNormalizedState B truth) (hs : s.raw.proof=h) :
    ∃ t,s.walk xs=some t ∧ t.raw.proof=q := by
  induction path generalizing s with
  | same h => exact ⟨s,rfl,hs⟩
  | step choice rest ih =>
    rw [← hs] at choice
    obtain ⟨c,hc,hq⟩ := s.stepMatches _ _ choice
    obtain ⟨t,ht,hp⟩ := ih c.next hq
    exact ⟨t,by simp [walk,hc,ht],hp⟩

theorem LegalNormalizedState.walkBound {B : Bank} {truth : Nat → List Nat → Bool}
    (s : LegalNormalizedState B truth) (xs : List Nat) (b : Term)
    (hs : LT s.raw.term b) (t : LegalNormalizedState B truth) (ht : s.walk xs=some t) :
    LT t.raw.term b := by
  induction xs generalizing s with
  | nil =>
    change some s=some t at ht
    cases ht
    exact hs
  | cons n ns ih =>
    cases he : s.step n with
    | none => simp [walk,he] at ht
    | some c =>
      have h := ih c.next (trans c.strict hs) (by simpa [walk,he] using ht)
      exact h

/-- Every explicit actual child path of the compiled normalized source
receives a literal legal countable term below the same fixed finite
root tower. This bound is independent of the path length. -/
theorem compileLegalPath (B : Bank) (truth : Nat → List Nat → Bool)
    (ν : Nat) (hν : 0<ν) (h : Proof) (hi : h.initial) (hg : h.grade≤ν)
    (xs : List Nat) (q : Proof)
    (hp : ActualPath B truth (.D 0 (EIter h.degree h)) xs q) :
    ∃ t,(compileLegal B truth ν hν h hi hg).walk xs=some t ∧ t.raw.proof=q ∧
      Legal t.raw.term ∧ LT t.raw.term (D 1 .zero) ∧
      LT t.raw.term (D 0 (wrapIter ν h.degree (D ν (D ν (D ν .zero))))) := by
  let s := compileLegal B truth ν hν h hi hg
  obtain ⟨t,ht,hq⟩ := LegalNormalizedState.walkComplete hp s rfl
  exact ⟨t,ht,hq,t.legal,t.countable,
    s.walkBound xs _ (compileRawRootBound B truth ν hν h hi hg) t ht⟩

#print axioms compileLegalPath
#print axioms LegalNormalizedState.walkComplete
#print axioms RestrictedPath.legalCountable
#print axioms LegalNormalizedState.stepComplete
#print axioms LegalNormalizedState.walkExtendStrict

end ID
end ParameterFreeReaders.Buchholz
