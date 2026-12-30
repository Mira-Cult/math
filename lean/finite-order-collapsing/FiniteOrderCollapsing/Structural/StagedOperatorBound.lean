import FiniteOrderCollapsing.Structural.StructuralTrace
/-! Uniform static upper marker for each certified typed operator. Appending
a singleton (empty-support) endpoint to each actual finite-trace dilator
allows a direct literal ψ bound without evaluating the program or its
symbolic structural cost. It does not change grade-exact cofinality. -/
namespace StagedOperatorBound
open FiniteTrace
open FiniteTrace.OperatorCertificate (Cert extract costSize)
open FiniteTrace.StructuralTrace (Trace assignPosition sourceStage translateMarker)
open Aperture.Tier
open Aperture.Tier.Native (CBV)

inductive Label where
  | position (trace : Trace)
  | endpoint (operator : Cert)
  deriving Repr, DecidableEq

def operator : Label → Cert
  | .position t => t.operator
  | .endpoint e => e

def legal (g s : Nat) (a : Label) (n : Nat) : Bool :=
  match a with
  | .position t => StructuralTrace.legal g s t n
  | .endpoint e => OperatorCertificate.admitted (min g s) s e && n == 0

def cmp (a b : Label) (cross : Nat → Nat → Ordering) : Ordering :=
  match StructuralMajorant.pathCmp (OperatorCertificate.tokens (operator a))
      (OperatorCertificate.tokens (operator b)) with
  | .lt => .lt
  | .gt => .gt
  | .eq => match a,b with
      | .position x,.position y => StructuralTrace.pathCmp cross x.path y.path
      | .position _,.endpoint _ => .lt
      | .endpoint _,.position _ => .gt
      | .endpoint _,.endpoint _ => .eq

def spec : StagedBH.TraceSpec Label := ⟨legal,cmp⟩

def bound (e : Cert) (s : Nat) : StagedBH.Term Label :=
  StagedBH.Term.psi s (.endpoint e) []

def assign (e : Cert) (s : Nat) (p : List (Nat × Nat)) : Option (StagedBH.Term Label) := do
  let (q,k) ← translateMarker (StructuralMajorant.assign (OperatorCertificate.source e)) p
  return StagedBH.Term.psi s (.position ⟨e,q⟩) (StagedBH.omegaSupports s (List.range k))

/-- The endpoint is literal closed syntax, computed from certificate data
only, with no structural-evaluator or proof-search call. -/
def boundSource {g : Nat} {m : Aperture.Pure.S} {a : Aperture.Tier.Ty}
    (d : CBV g [] m a) : StagedBH.Term Label :=
  bound (extract d) (sourceStage g (extract d))

def assignSource {g : Nat} {m : Aperture.Pure.S} {a : Aperture.Tier.Ty}
    (d : CBV g [] m a) (p : List (Nat × Nat)) : Option (StagedBH.Term Label) :=
  assign (extract d) (sourceStage g (extract d)) p

theorem boundLegal {e : Cert} {g s : Nat}
    (h : OperatorCertificate.admitted (min g s) s e = true) :
    StagedBH.legal spec g (bound e s) = true := by
  unfold bound
  rw [StagedBH.psiLegalEquation]
  simp [spec,legal,h,StagedBH.strictInc]

theorem boundSourceLegal {g : Nat} {m : Aperture.Pure.S} {a : Aperture.Tier.Ty}
    (d : CBV g [] m a) : StagedBH.legal spec g (boundSource d) = true :=
  boundLegal (StructuralTrace.sourceAdmitted d)

private theorem cmpPos (t v : Trace) (f : Nat → Nat → Ordering) :
    cmp (.position t) (.position v) f = StructuralTrace.cmp t v f := by
  rfl

private theorem positionBelowBound (e : Cert) (p : StructuralTrace.Path) (s : Nat) (ns : List Nat) :
    StagedBH.compare spec (StagedBH.Term.psi s (.position ⟨e,p⟩) (StagedBH.omegaSupports s ns)) (bound e s) = .lt := by
  change StagedBH.compare spec _ (StagedBH.Term.psi s (.endpoint e) (StagedBH.omegaSupports s [])) = .lt
  rw [StagedBH.sourceImageCompare]
  have h := (StructuralMajorant.pathCmpEq (OperatorCertificate.tokens e) (OperatorCertificate.tokens e)).mpr rfl
  simp [spec,cmp,operator,h]

theorem assignBelowBound {e : Cert} {s : Nat} {p : List (Nat × Nat)} {v : StagedBH.Term Label}
    (h : assign e s p = some v) : StagedBH.compare spec v (bound e s) = .lt := by
  unfold assign at h
  cases eq : translateMarker (StructuralMajorant.assign (OperatorCertificate.source e)) p with
  | none => simp [eq] at h
  | some a =>
    rcases a with ⟨q,k⟩
    simp [eq] at h
    subst v
    exact positionBelowBound e q s _

theorem sourceBelowBound {g : Nat} {m : Aperture.Pure.S} {a : Aperture.Tier.Ty}
    (d : CBV g [] m a) {p : List (Nat × Nat)} {v : StagedBH.Term Label}
    (h : assignSource d p = some v) :
    StagedBH.compare spec v (boundSource d) = .lt := assignBelowBound h

/-- Exact source-position comparison survives insertion of the endpoint. -/
theorem assignedCompare {e : Cert} {s : Nat} {p q : List (Nat × Nat)}
    {x y : StagedBH.Term Label} (hp : assign e s p = some x) (hq : assign e s q = some y) :
    StagedBH.compare spec x y = StructuralMajorant.pathCmp (p.map Prod.fst) (q.map Prod.fst) := by
  unfold assign at hp hq
  cases ep : translateMarker (StructuralMajorant.assign (OperatorCertificate.source e)) p with
  | none => simp [ep] at hp
  | some a =>
    rcases a with ⟨pp,k⟩
    cases eq : translateMarker (StructuralMajorant.assign (OperatorCertificate.source e)) q with
    | none => simp [eq] at hq
    | some b =>
      rcases b with ⟨qq,l⟩
      simp [ep] at hp; simp [eq] at hq
      subst x; subst y
      rw [StagedBH.sourceImageCompare]
      change cmp (.position ⟨e,pp⟩) (.position ⟨e,qq⟩) _ = _
      rw [cmpPos]
      have hpx : assignPosition e s p = some (StagedBH.Term.psi s ⟨e,pp⟩ (StagedBH.omegaSupports s (List.range k))) := by
        simp [assignPosition,ep]
      have hqy : assignPosition e s q = some (StagedBH.Term.psi s ⟨e,qq⟩ (StagedBH.omegaSupports s (List.range l))) := by
        simp [assignPosition,eq]
      have h := StructuralTrace.assignedCompare hpx hqy
      rw [StagedBH.sourceImageCompare] at h
      exact h

theorem assignedLegal {e : Cert} {g s : Nat} {p : List (Nat × Nat)}
    (he : OperatorCertificate.admitted (min g s) s e = true)
    (hp : StructuralMajorant.checked (StructuralMajorant.assign (OperatorCertificate.source e)) p = true) :
    ∃ t, assign e s p = some t ∧ StagedBH.legal spec g t = true := by
  obtain ⟨q,k,eq,hq,hs⟩ := StructuralTrace.translateSound _ p hp
  refine ⟨StagedBH.Term.psi s (.position ⟨e,q⟩) (StagedBH.omegaSupports s (List.range k)),?_,?_⟩
  · simp [assign,eq]
  · rw [StagedBH.sourceImageLegal]
    have hst := StructuralTrace.omegaStrictInc s (List.range k) List.pairwise_lt_range
    rw [StagedBH.omegaSupportsInc] at hst
    simp [spec,legal,StructuralTrace.legal,he,hq,StructuralTrace.coversExact hs,hst]

theorem sourceAssignment {g : Nat} {m : Aperture.Pure.S} {a : Aperture.Tier.Ty}
    (d : CBV g [] m a) (p : List (Nat × Nat))
    (hp : StructuralMajorant.checked (StructuralMajorant.assign m) p = true) :
    ∃ t, assignSource d p = some t ∧ StagedBH.legal spec g t = true ∧
       StagedBH.compare spec t (boundSource d) = .lt := by
  have he : OperatorCertificate.source (extract d) = m := OperatorCertificate.extractSource d
  obtain ⟨t,ha,hl⟩ := assignedLegal (StructuralTrace.sourceAdmitted d) (he.symm ▸ hp)
  exact ⟨t,ha,hl,sourceBelowBound d ha⟩

theorem sourceDescent {g : Nat} {m : Aperture.Pure.S} {a : Aperture.Tier.Ty}
    (d : CBV g [] m a) {p q : List (Nat × Nat)}
    (step : StructuralMajorant.compareChecked (StructuralMajorant.assign m) p q = some .lt) :
    ∃ x y, assignSource d p = some x ∧ assignSource d q = some y ∧
       StagedBH.legal spec g x = true ∧ StagedBH.legal spec g y = true ∧
       StagedBH.compare spec x y = .lt ∧ StagedBH.compare spec y (boundSource d) = .lt := by
  unfold StructuralMajorant.compareChecked at step
  split at step
  · rename_i hh
    have e : StructuralMajorant.checked (StructuralMajorant.assign m) p = true ∧
        StructuralMajorant.checked (StructuralMajorant.assign m) q = true := by simpa using hh
    obtain ⟨x,hx,hx',hx''⟩ := sourceAssignment d p e.1
    obtain ⟨y,hy,hy',hy''⟩ := sourceAssignment d q e.2
    exact ⟨x,y,hx,hy,hx',hy',(assignedCompare hx hy).trans (Option.some.inj step),hy''⟩
  · contradiction

#print axioms boundSourceLegal
#print axioms sourceBelowBound
#print axioms sourceAssignment
#print axioms sourceDescent
end StagedOperatorBound
