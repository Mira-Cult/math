import PRALogic.CompactEquality
import PRALogic.CertificateBuilder

/-! Direct checked proof table with backward premise references. Validation
uses local rules, structural syntax equality, and bounded indexed reads.
It never builds or pairs an unrolled proof tree. Expansion is optional and
proved to agree with the original abstract tree checker. -/
set_option autoImplicit false
namespace Aperture.PRA.Object.Certificates.Compact

structure Row where
  rule : Rule
  refs : List Nat

def refsOK (prior : Array Judgment) : List Judgment → List Nat → Bool
  | [],[]=>true
  | p::ps,i::is=>
    (match prior[i]? with | none=>false | some q=>judgmentEq q p) &&
      refsOK prior ps is
  | _,_=>false

theorem refsAt (prior : Array Judgment) (ps : List Judgment) (rs : List Nat)
    (h : refsOK prior ps rs=true) (i : Nat) (hi:i<ps.length) :
    prior[(rs[i]?).getD 0]?=some ps[i] := by
  induction ps generalizing rs i with
  | nil=>simp at hi
  | cons p ps ih =>
    cases rs with
    | nil=>simp [refsOK] at h
    | cons r rs =>
      simp only [refsOK,Bool.and_eq_true] at h
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero,Option.getD_some,List.getElem_cons_zero]
        cases e:prior[r]? with
        | none=>simp [e] at h
        | some q =>
          rw [e] at h
          rw [judgmentEqExact] at h
          exact congrArg some h.1
      | succ i =>
        simp only [List.getElem?_cons_succ,List.getElem_cons_succ]
        exact ih rs h.2 i (by simpa using hi)

def rowOK (prior : Array Judgment) (r : Row) : Bool :=
  side r.rule && refsOK prior r.rule.premises r.refs

def SoundRows (prior : Array Judgment) : Prop :=
  ∀ (i:Nat) (p:Judgment),prior[i]?=some p → p.derivable

theorem rowSound (prior : Array Judgment) (r : Row) (h : rowOK prior r=true)
    (hp : SoundRows prior) : r.rule.conclusion.derivable := by
  unfold rowOK at h
  rw [Bool.and_eq_true] at h
  apply r.rule.sound ((sideExact _).mp h.1)
  intro p hm
  obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp hm
  exact hp _ p ((refsAt prior r.rule.premises r.refs h.2 i hi).trans (congrArg some eq))

def runRows : List Row → Array Judgment → Option (Array Judgment)
  | [],prior=>some prior
  | r::rs,prior=>if rowOK prior r then runRows rs (prior.push r.rule.conclusion) else none

theorem runRowsSound (rs : List Row) (prior out : Array Judgment) (h : runRows rs prior=some out)
    (hp : SoundRows prior) : SoundRows out := by
  induction rs generalizing prior with
  | nil=>simp only [runRows,Option.some.injEq] at h;subst out;exact hp
  | cons r rs ih =>
    unfold runRows at h
    split at h
    · rename_i good
      apply ih _ h
      intro i p hi
      rw [Array.getElem?_push] at hi
      split at hi
      · cases hi
        exact rowSound _ _ good hp
      · exact hp _ _ hi
    · contradiction

/-- Check a selected root of a compact proof table. All rows must be
valid, with each reference pointing into the strictly earlier prefix. -/
def checkTable (rs : List Row) (root : Nat) (target : Judgment) : Bool :=
  match runRows rs #[] with
  | none=>false
  | some out=>match out[root]? with
    | none=>false
    | some p=>judgmentEq p target

theorem checkTableSound (rs : List Row) (root : Nat) (target : Judgment)
    (h:checkTable rs root target=true) : target.derivable := by
  unfold checkTable at h
  cases hr:runRows rs #[] with
  | none=>simp [hr] at h
  | some out =>
    rw [hr] at h
    change (match out[root]? with | none=>false | some p=>judgmentEq p target)=true at h
    cases he:out[root]? with
    | none=>simp [he] at h
    | some p=>
      rw [he,judgmentEqExact] at h
      subst target
      exact runRowsSound rs #[] out hr (by intro i p e; simp at e) root p he

private def defaultProof : Proof :=
  .node (.refl [] .zero) (fun i=>i.elim0)

/-- Optional tree expansion, not used by direct validation. An earlier
node may be referenced many times; this builds the exact abstract
children of the original proof constructor. No numeric pairing here. -/
def expandRow (prior : Array Proof) (r : Row) : Proof :=
  .node r.rule (fun i=>(prior[(r.refs[i.val]?).getD 0]?).getD defaultProof)

def expandRows : List Row → Array Proof → Array Proof
  | [],prior=>prior
  | r::rs,prior=>expandRows rs (prior.push (expandRow prior r))

def SoundProofs (prior : Array Proof) : Prop :=
  ∀ (i:Nat) (p:Proof),prior[i]?=some p→Accepted p p.judgment

theorem expandRowSound (prior : Array Proof) (r : Row)
    (h:rowOK (prior.map Proof.judgment) r=true) (hp:SoundProofs prior) :
    Accepted (expandRow prior r) r.rule.conclusion := by
  unfold rowOK at h
  rw [Bool.and_eq_true] at h
  apply Accepted.node
  · exact (sideExact _).mp h.1
  · intro i
    have e:=refsAt (prior.map Proof.judgment) r.rule.premises r.refs h.2 i.val i.isLt
    rw [Array.getElem?_map] at e
    let j:=(r.refs[i.val]?).getD 0
    change (prior[j]?).map Proof.judgment=some (r.rule.premises.get i) at e
    cases he:prior[j]? with
    | none=>simp [he] at e
    | some p =>
      rw [he,Option.map_some,Option.some.injEq] at e
      change Accepted p (r.rule.premises.get i)
      rw [←e]
      exact hp j p he

theorem expandRowsSound (rs : List Row) (prior : Array Proof) (out : Array Judgment)
    (h:runRows rs (prior.map Proof.judgment)=some out) (hp:SoundProofs prior) :
    (expandRows rs prior).map Proof.judgment=out ∧ SoundProofs (expandRows rs prior) := by
  induction rs generalizing prior with
  | nil=>
    simp only [runRows,Option.some.injEq] at h
    exact ⟨h,hp⟩
  | cons r rs ih=>
    unfold runRows at h
    split at h
    · rename_i good
      unfold expandRows
      apply ih
      · rw [Array.map_push]
        exact h
      · intro i p he
        rw [Array.getElem?_push] at he
        split at he
        · cases he
          exact expandRowSound prior r good hp
        · exact hp _ _ he
    · contradiction

theorem checkTableTreeAgreement (rs : List Row) (root : Nat) (target : Judgment)
    (h:checkTable rs root target=true) :
    ∃ p,(expandRows rs #[])[root]?=some p ∧ Accepted p target := by
  unfold checkTable at h
  cases hr:runRows rs #[] with
  | none=>simp [hr] at h
  | some out =>
    rw [hr] at h
    change (match out[root]? with | none=>false | some p=>judgmentEq p target)=true at h
    cases he:out[root]? with
    | none=>simp [he] at h
    | some j =>
      rw [he,judgmentEqExact] at h
      subst target
      have hs:=expandRowsSound rs #[] out (by simpa using hr) (by intro i p h; simp at h)
      rw [←hs.1,Array.getElem?_map] at he
      cases e:(expandRows rs #[])[root]? with
      | none=>simp [e] at he
      | some p =>
        rw [e,Option.map_some,Option.some.injEq] at he
        exact ⟨p,rfl,he ▸ hs.2 root p e⟩

#print axioms checkTableSound
#print axioms checkTableTreeAgreement
end Aperture.PRA.Object.Certificates.Compact
