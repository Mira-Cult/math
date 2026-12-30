import FiniteOrderCollapsing.Structural.StagedOperatorBound
import CollapsingOrdinals.SingleBH
/-! A single, unstratified BH term grammar. The only complexity cutoff used
in the calibration proof is computed from the finite term; neither a stage
index nor copies of earlier stages occur in the surface syntax. -/
namespace FlatBH
open StagedBH
open StagedOperatorBound
open FiniteTrace.OperatorCertificate (Cert costSize actualGrade extract)

abbrev Term := StagedBH.Term Label

def weight (a : Label) : Nat := max (costSize (operator a)) (actualGrade (operator a))

private theorem admittedAtCut {g h d w : Nat} {e : Cert}
    (hlegal : FiniteTrace.OperatorCertificate.admitted (min g w) d e = true)
    (hh : actualGrade e ≤ h) : FiniteTrace.OperatorCertificate.admitted (min h w) d e = true := by
  simp only [FiniteTrace.OperatorCertificate.admitted,Bool.and_eq_true,decide_eq_true_eq] at hlegal ⊢
  have ha : actualGrade e ≤ min h w := Nat.le_min.mpr ⟨hh,Nat.le_trans hlegal.1.2 (Nat.min_le_right _ _)⟩
  exact ⟨⟨hlegal.1.1,ha⟩,(FiniteTrace.OperatorCertificate.gradeStable e _ _ hlegal.1.2 ha) ▸ hlegal.2⟩

private theorem traceAtCut {g h : Nat} {t : Label} {n : Nat}
    (hle : weight t ≤ h) (hl : StagedOperatorBound.legal g (weight t) t n = true) : StagedOperatorBound.legal h (weight t) t n = true := by
  have hg : actualGrade (operator t) ≤ h := Nat.le_trans (Nat.le_max_right _ _) hle
  cases t with
  | position tr =>
    simp only [StagedOperatorBound.legal,FiniteTrace.StructuralTrace.legal,Bool.and_eq_true] at hl ⊢
    exact ⟨⟨admittedAtCut hl.1.1 hg,hl.1.2⟩,hl.2⟩
  | endpoint e =>
    simp only [StagedOperatorBound.legal,Bool.and_eq_true] at hl ⊢
    exact ⟨admittedAtCut hl.1 hg,hl.2⟩

/-- Thin concrete instance: all intrinsic order and cutoff work is in SingleBH. -/
def config : SingleBH.Config Label := ⟨weight,fun g a n => StagedOperatorBound.legal g (weight a) a n,cmp,fun hw hl => traceAtCut hw hl⟩

abbrev traceCmp := config.traceCmp
abbrev spec := config.spec
abbrev valid := config.valid
abbrev compare := config.compare
abbrev bounded := config.bounded
abbrev level := config.level
abbrev validMaster := config.validMaster

-- These declarations expose the established generic theorems for this instance.
abbrev boundedPsi := config.boundedPsi
abbrev validStage := @SingleBH.Config.validStage _ config
abbrev validSupport := @SingleBH.Config.validSupport _ config
abbrev cutoff := config.cutoff
abbrev levelBound := config.levelBound
abbrev unionWF := config.unionWF
abbrev gradeAtCut := config.gradeAtCut
abbrev masterIff := config.masterIff
abbrev masterCutIff := config.masterCutIff
abbrev masterWF := config.masterWF

-- The underlying generic kernel is reused with its stage parameter fixed to 0.
notation "ω[" n "]" => (StagedBH.Term.omega 0 n : Term)
syntax "ψ(" term ";" term,* ")" : term
macro_rules
  | `(ψ($t:term; $xs:term,*)) => `(show Term from StagedBH.Term.psi 0 $t [$xs,*])

open Aperture.Tier
open Aperture.Tier.Native (CBV)

def boundSource {g : Nat} {m : Aperture.Pure.S} {a : Ty} (d : CBV g [] m a) : Term := ψ(Label.endpoint (extract d);)

def marker (e : Cert) (p : List (Nat × Nat)) : Option Term := StagedOperatorBound.assign e 0 p

def assignSource {g : Nat} {m : Aperture.Pure.S} {a : Ty} (d : CBV g [] m a) (p : List (Nat × Nat)) : Option Term := marker (extract d) p

private theorem admittedWeight {g : Nat} {m : Aperture.Pure.S} {a : Ty} (d : CBV g [] m a) :
    FiniteTrace.OperatorCertificate.admitted (min g (weight (.endpoint (extract d)))) (weight (.endpoint (extract d))) (extract d) = true := by
  have he := FiniteTrace.OperatorCertificate.admittedExtract d
  simp only [FiniteTrace.OperatorCertificate.admitted, Bool.and_eq_true, decide_eq_true_eq] at he ⊢
  simp only [weight,operator]
  have hmin : actualGrade (extract d) ≤ min g (max (costSize (extract d)) (actualGrade (extract d))) := by
    exact Nat.le_min.mpr ⟨he.1.2, Nat.le_max_right _ _⟩
  exact ⟨⟨Nat.le_max_left _ _, hmin⟩,
    (FiniteTrace.OperatorCertificate.gradeStable _ g _ he.1.2 hmin) ▸ he.2⟩

theorem boundSourceLegal {g : Nat} {m : Aperture.Pure.S} {a : Ty} (d : CBV g [] m a) :
    valid g (boundSource d) = true := by
  unfold boundSource valid SingleBH.Config.valid
  rw [StagedBH.psiLegalEquation]
  simp [SingleBH.Config.spec,config,StagedOperatorBound.legal,admittedWeight d,StagedBH.strictInc,StagedBH.Term.stage]

/-- Image comparison is unchanged on each operator's original source marks. -/
private theorem sameTraceCmp (e : Cert) (a b : Label) (cross : Nat → Nat → Ordering)
    (ha : operator a = e) (hb : operator b = e) : traceCmp a b cross = cmp a b cross := by
  simp [traceCmp,SingleBH.Config.traceCmp,config,weight,ha,hb]

theorem assignedCompare {e : Cert} {p q : List (Nat × Nat)} {x y : Term}
    (hp : marker e p = some x) (hq : marker e q = some y) :
    compare x y = FiniteTrace.StructuralMajorant.pathCmp (p.map Prod.fst) (q.map Prod.fst) := by
  have old := StagedOperatorBound.assignedCompare (s := 0) hp hq
  unfold marker StagedOperatorBound.assign at hp hq
  cases ep : FiniteTrace.StructuralTrace.translateMarker (FiniteTrace.StructuralMajorant.assign (FiniteTrace.OperatorCertificate.source e)) p with
  | none => simp [ep] at hp
  | some v =>
    obtain ⟨pp,k⟩ := v
    cases eq : FiniteTrace.StructuralTrace.translateMarker (FiniteTrace.StructuralMajorant.assign (FiniteTrace.OperatorCertificate.source e)) q with
    | none => simp [eq] at hq
    | some w =>
      obtain ⟨qq,l⟩ := w
      simp [ep] at hp; simp [eq] at hq
      subst x; subst y
      unfold compare SingleBH.Config.compare at *
      rw [StagedBH.sourceImageCompare] at old ⊢
      change traceCmp _ _ _ = _
      rw [sameTraceCmp e _ _ _ rfl rfl]
      exact old

theorem sourceBelowBound {g : Nat} {m : Aperture.Pure.S} {a : Ty} (d : CBV g [] m a)
    {p : List (Nat × Nat)} {x : Term} (h : assignSource d p = some x) :
    compare x (boundSource d) = .lt := by
  have old := StagedOperatorBound.assignBelowBound (s := 0) h
  unfold assignSource marker StagedOperatorBound.assign at h
  cases ep : FiniteTrace.StructuralTrace.translateMarker (FiniteTrace.StructuralMajorant.assign (FiniteTrace.OperatorCertificate.source (extract d))) p with
  | none => simp [ep] at h
  | some v =>
    obtain ⟨pp,k⟩ := v
    simp [ep] at h
    subst x
    unfold compare SingleBH.Config.compare boundSource
    change StagedBH.compare spec _ (.psi 0 (.endpoint (extract d)) (StagedBH.omegaSupports 0 [])) = _
    rw [StagedBH.sourceImageCompare]
    change traceCmp _ _ _ = _
    rw [sameTraceCmp (extract d) _ _ _ rfl rfl]
    unfold StagedOperatorBound.bound at old
    change StagedBH.compare StagedOperatorBound.spec _ (.psi 0 (.endpoint (extract d)) (StagedBH.omegaSupports 0 [])) = _ at old
    rw [StagedBH.sourceImageCompare] at old
    exact old

theorem sourceAssignment {g : Nat} {m : Aperture.Pure.S} {a : Ty} (d : CBV g [] m a) (p : List (Nat × Nat))
    (hp : FiniteTrace.StructuralMajorant.checked (FiniteTrace.StructuralMajorant.assign m) p = true) :
    ∃ x, assignSource d p = some x ∧ valid g x = true ∧ compare x (boundSource d) = .lt := by
  have he : FiniteTrace.OperatorCertificate.source (extract d) = m := FiniteTrace.OperatorCertificate.extractSource d
  obtain ⟨q,k,eq,hq,hs⟩ := FiniteTrace.StructuralTrace.translateSound _ p (he.symm ▸ hp)
  let x : Term := .psi 0 (.position ⟨extract d,q⟩) (StagedBH.omegaSupports 0 (List.range k))
  have hx : assignSource d p = some x := by simp [assignSource,marker,StagedOperatorBound.assign,eq,x]
  refine ⟨x,hx,?_,sourceBelowBound d hx⟩
  unfold x valid SingleBH.Config.valid
  rw [StagedBH.sourceImageLegal]
  have hst := FiniteTrace.StructuralTrace.omegaStrictInc 0 (List.range k) List.pairwise_lt_range
  rw [StagedBH.omegaSupportsInc] at hst
  have hw := admittedWeight d
  simpa [StagedBH.Term.stage,SingleBH.Config.spec,config,StagedOperatorBound.legal,FiniteTrace.StructuralTrace.legal,weight,operator,hq,FiniteTrace.StructuralTrace.coversExact hs,hst] using hw

theorem sourceDescent {g : Nat} {m : Aperture.Pure.S} {a : Ty} (d : CBV g [] m a) {p q : List (Nat × Nat)}
    (step : FiniteTrace.StructuralMajorant.compareChecked (FiniteTrace.StructuralMajorant.assign m) p q = some .lt) :
    ∃ x y, assignSource d p = some x ∧ assignSource d q = some y ∧ valid g x = true ∧ valid g y = true ∧
      compare x y = .lt ∧ compare y (boundSource d) = .lt := by
  unfold FiniteTrace.StructuralMajorant.compareChecked at step
  split at step
  · rename_i hh
    have e : FiniteTrace.StructuralMajorant.checked (FiniteTrace.StructuralMajorant.assign m) p = true ∧
      FiniteTrace.StructuralMajorant.checked (FiniteTrace.StructuralMajorant.assign m) q = true := by simpa using hh
    obtain ⟨x,hx,hx',hx''⟩ := sourceAssignment d p e.1
    obtain ⟨y,hy,hy',hy''⟩ := sourceAssignment d q e.2
    exact ⟨x,y,hx,hy,hx',hy',(assignedCompare hx hy).trans (Option.some.inj step),hy''⟩
  · contradiction

#print axioms levelBound
#print axioms unionWF
#print axioms boundSourceLegal
#print axioms assignedCompare
#print axioms sourceDescent
#print axioms validSupport
#print axioms cutoff
end FlatBH
