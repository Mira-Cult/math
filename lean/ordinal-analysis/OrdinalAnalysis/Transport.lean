import OrdinalAnalysis.Adapters

set_option autoImplicit false
namespace OrdinalAnalysis.Transport
open Operational
open Capability.Reduction

universe u v w

/-- A dependent partial compiler may be reused before building a runtime
profile. The output type at a smaller input is exactly the stronger
output type at its translated input, not an unverified cast. Exact source
admission in both directions is needed for a direct, unfiltered call. -/
def checkedCompiler {Small : Type u} {Large : Type v} {Out : Large → Type w}
    {admitSmall : Small → Prop} {admitLarge : Large → Prop}
    {validLarge : (x : Large) → Out x → Prop} (C : CheckedCompiler Large Out admitLarge validLarge)
    (translate : Small → Large) (validSmall : (x : Small) → Out (translate x) → Prop)
    (admission : ∀ x, admitLarge (translate x) ↔ admitSmall x)
    (fragment : ∀ x o, admitSmall x → validLarge (translate x) o → validSmall x o) :
    CheckedCompiler Small (fun x => Out (translate x)) admitSmall validSmall where
  compile := fun x => C.compile (translate x)
  exact := fun x => (C.exact (translate x)).trans (admission x)
  sound := by
    intro x o h
    have ha : admitLarge (translate x) := (C.exact _).mp (by simp [h])
    exact fragment x o ((admission x).mp ha) (C.sound _ _ h)

/-- When only forward admission is known, use the smaller source's own
exact checker to reject its malformed inputs, instead of accidentally
admitting them whenever their translated codes happen to be legal. -/
def guardedCheckedCompiler {Small : Type u} {Large : Type v} {Out : Large → Type w}
    {admitSmall : Small → Prop} {admitLarge : Large → Prop}
    {validLarge : (x : Large) → Out x → Prop} (C : CheckedCompiler Large Out admitLarge validLarge)
    (translate : Small → Large) (validSmall : (x : Small) → Out (translate x) → Prop)
    (check : Small → Bool) (checkExact : ∀ x, check x = true ↔ admitSmall x)
    (admission : ∀ x, admitSmall x → admitLarge (translate x))
    (fragment : ∀ x o, admitSmall x → validLarge (translate x) o → validSmall x o) :
    CheckedCompiler Small (fun x => Out (translate x)) admitSmall validSmall where
  compile := fun x => if check x then C.compile (translate x) else none
  exact := by
    intro x
    cases h : check x
    · refine ⟨fun h' => ?_,fun ha => ?_⟩
      · simp at h'
      · have := (checkExact x).mpr ha
        simp [h] at this
    · have ha := (checkExact x).mp h
      simp [(C.exact _).mpr (admission x ha),ha]
  sound := by
    intro x o h
    cases hc : check x
    · simp [hc] at h
    · have hs : C.compile (translate x) = some o := by simpa [hc] using h
      exact fragment x o ((checkExact x).mp hc) (C.sound _ _ hs)

def strongLabel {S : Signature} {D : TransportSource S} :
    Label D.signature → Label S
  | .quiet arm => .quiet arm
  | .answer port n => .answer port n

def weakLabel {S : Signature} {D : TransportSource S} :
    Label S → Label D.signature
  | .quiet arm => .quiet arm
  | .answer port n => .answer port n

@[simp] theorem strong_weak {S : Signature} {D : TransportSource S} (l : Label S) :
    strongLabel (weakLabel (D := D) l) = l := by cases l <;> rfl

/-- The source restriction does not rename runtime objects. The only
nontrivial label conversion changes which signature indexes the same arm,
port and reply types. The policy restricts steps and legal replies together. -/
def target {S : Signature} (D : TransportSource S) (T : Target S)
    (F : SourceTranslation D) (P : RuntimePolicy S)
    (fragment : D.Proof → S.Program → Prop) : Target D.signature where
  source := D.admitted
  contradiction := D.contradiction
  infer := D.infer
  ordinaryWitness := D.ordinaryWitness
  typed := fun p w => T.typed (F.proof p) w ∧ fragment p w
  enters := T.enters
  step := fun x l y => T.step x (strongLabel l) y ∧ P.allow x (strongLabel l) = true
  waiting := T.waiting
  owns := T.owns
  legalReply := fun x port n => T.legalReply x port n ∧ P.allow x (.answer port n) = true
  finished := fun x p => T.finished x (F.proof p)
  belongs := T.belongs
  consumed := T.consumed
  edit := fun p port q => T.edit (F.proof p) port (F.proof q)
  owed := fun x port p => T.owed x port (F.proof p)
  normal := D.normal
  observeEdit := fun w x ls y port p q =>
    T.observeEdit w x (ls.map strongLabel) y port (F.proof p) (F.proof q)

/-- Actual typed weaker machine. The source proof is translated before
compilation or initialization. An allowed update is the actual stronger
machine update, with the same state and reply. -/
def machine {S : Signature} (D : TransportSource S) (M : Machine S)
    (F : SourceTranslation D) (P : RuntimePolicy S) : Machine D.signature where
  compile := fun p => M.compile (F.proof p)
  init := fun p => M.init (F.proof p)
  view := M.view
  update := fun x l =>
    if P.allow (M.view x) (strongLabel l) then M.update x (strongLabel l) else none
  valid := M.valid
  invariant := fun p x => D.admitted p ∧ M.invariant (F.proof p) x

theorem update_facts {S : Signature} {D : TransportSource S} {M : Machine S}
    {F : SourceTranslation D} {P : RuntimePolicy S} {x y : S.State} {l : Label D.signature}
    (h : (machine D M F P).update x l = some y) :
    M.update x (strongLabel l) = some y ∧ P.allow (M.view x) (strongLabel l) = true := by
  change (if P.allow (M.view x) (strongLabel l) then M.update x (strongLabel l) else none) = some y at h
  split at h
  next h' => exact ⟨h,h'⟩
  next => contradiction

theorem update_of_allowed {S : Signature} {D : TransportSource S} {M : Machine S}
    {F : SourceTranslation D} {P : RuntimePolicy S} {x y : S.State} {l : Label D.signature}
    (h : M.update x (strongLabel l) = some y)
    (h' : P.allow (M.view x) (strongLabel l) = true) :
    (machine D M F P).update x l = some y := by
  simp [machine, h, h'] <;> rfl

theorem compilation {S : Signature} {D : TransportSource S} {T : Target S}
    {M : Machine S} {F : SourceTranslation D} {P : RuntimePolicy S}
    {fragment : D.Proof → S.Program → Prop}
    (H : CompilationSpec T M)
    (adm : SourceAdmissionPreserved D T F) (frag : FragmentPreservingCompilation D M F fragment) :
    CompilationSpec (target D T F P fragment) (machine D M F P) :=
  ⟨fun p hp =>
    let h := H.total (F.proof p) (adm p hp)
    ⟨⟨h.1, frag p hp⟩, h.2⟩⟩

/-- Exact admission requires the reverse implication in addition to a
forward proof translation. -/
def sourceCheck {S : Signature} {D : TransportSource S} {T : Target S}
    {F : SourceTranslation D} {P : RuntimePolicy S}
    {fragment : D.Proof → S.Program → Prop}
    (H : SourceSpec T) (adm : SourceAdmissionPreserved D T F)
    (reflect : SourceAdmissionReflected D T F) :
    SourceSpec (target D T F P fragment) where
  check := fun p => H.check (F.proof p)
  exactCheck := fun p => ⟨fun h => reflect p ((H.exactCheck _).mp h),
    fun h => (H.exactCheck _).mpr (adm p h)⟩

theorem certificate {S : Signature} {D : TransportSource S} {T : Target S}
    {M : Machine S} {F : SourceTranslation D} {P : RuntimePolicy S}
    {fragment : D.Proof → S.Program → Prop}
    (H : CertificateSpec T M) (adm : SourceAdmissionPreserved D T F) :
    CertificateSpec (target D T F P fragment) (machine D M F P) := by
  constructor
  · intro p hp
    have h := H.initial (F.proof p) (adm p hp)
    exact ⟨⟨hp,h.1⟩,h.2⟩
  · intro p x l z hx step
    have h := H.preserved (F.proof p) x (strongLabel l) z hx.2
      (update_facts step).1
    exact ⟨⟨hx.1,h.1⟩,h.2⟩

theorem correspondence {S : Signature} {D : TransportSource S} {T : Target S}
    {M : Machine S} {F : SourceTranslation D} {P : RuntimePolicy S}
    {fragment : D.Proof → S.Program → Prop} (H : CorrespondenceSpec T M) :
    CorrespondenceSpec (target D T F P fragment) (machine D M F P) := by
  constructor
  · intro p x hx
    exact H.actual (F.proof p) x hx.2
  · intro p x l y hx hu
    have h := update_facts hu
    exact ⟨H.forward (F.proof p) x (strongLabel l) y hx.2 h.1,h.2⟩
  · intro p x l y hx hs
    obtain ⟨z,hu,hz,hv,he⟩ := H.complete (F.proof p) x (strongLabel l) y hx.2 hs.1
    exact ⟨z,update_of_allowed hu hs.2,⟨hx.1,hz⟩,hv,he⟩
  · intro p x port n y hx hs
    obtain ⟨hw,ho,hl,hf,hc⟩ := H.noFakeReply (F.proof p) x port n y hx.2 hs.1
    exact ⟨hw,ho,⟨hl,hs.2⟩,hf,hc⟩
  · intro p x l y port hx hs hc
    exact H.keepsConsumed (F.proof p) x (strongLabel l) y port hx.2 hs.1 hc
  · intro p x port n hx hw hl
    obtain ⟨y,hs⟩ := H.allReplies (F.proof p) x port n hx.2 hw hl.1
    exact ⟨y,hs,hl.2⟩

private theorem mapOptionInjective {A B : Type} {f : A → B}
    (inj : ∀ a b, f a = f b → a = b) (a b : Option A)
    (h : a.map f = b.map f) : a = b := by
  cases a <;> cases b
  · rfl
  · contradiction
  · contradiction
  · congr
    apply inj
    exact Option.some.inj h

theorem progress {S : Signature} {D : TransportSource S} {T : Target S}
    {M : Machine S} {F : SourceTranslation D} {P : RuntimePolicy S}
    {fragment : D.Proof → S.Program → Prop}
    (H : ProgressSpec T M)
    (quiet : PolicyQuietRetention D T M F P)
    (lift : SourceTerminalLift D T M F)
    (norm : SourceNormalizationReflected D T F)
    (infer : SourceInferenceCommutes D T F)
    (inj : SourceJudgmentInjective D F)
    (bad : SourceContradictionPreserved D T F) :
    ProgressSpec (target D T F P fragment) (machine D M F P) := by
  constructor
  · intro p x hx
    rcases H.progress (F.proof p) x hx.2 with hs | hw | ⟨q,hq⟩
    · obtain ⟨arm,y,hs,ha⟩ := quiet p x hx.1 hx.2 hs
      exact Or.inl ⟨arm,y,hs,ha⟩
    · exact Or.inr (Or.inl hw)
    · exact Or.inr (Or.inr (lift p x q hx.1 hx.2 hq))
  · intro p x q hx hq
    have h := H.terminal (F.proof p) x (F.proof q) hx.2 hq
    refine ⟨norm p q hx.1 h.1, mapOptionInjective inj _ _ ?_⟩
    exact (infer p).trans (h.2.trans (infer q).symm)
  · intro p x q hp hx hq
    exact H.badTerminal (F.proof p) x (F.proof q) (bad p hp) hx.2 hq

/-- Full operational transport needs the independently checked source
and policy laws. There is no assertion about a cofinal ordinal or a
literal weak-base proof in the result. -/
theorem operational {S : Signature} {D : TransportSource S} {T : Target S}
    {M : Machine S} {F : SourceTranslation D} {P : RuntimePolicy S}
    {fragment : D.Proof → S.Program → Prop}
    (H : OperationalSpec T M)
    (adm : SourceAdmissionPreserved D T F)
    (frag : FragmentPreservingCompilation D M F fragment)
    (quiet : PolicyQuietRetention D T M F P)
    (lift : SourceTerminalLift D T M F)
    (norm : SourceNormalizationReflected D T F)
    (infer : SourceInferenceCommutes D T F)
    (inj : SourceJudgmentInjective D F)
    (bad : SourceContradictionPreserved D T F)
    (badSource : ∀ p, D.contradiction p → D.admitted p) :
    OperationalSpec (target D T F P fragment) (machine D M F P) :=
  ⟨compilation H.compilation adm frag, correspondence H.correspondence,
    progress H.progress quiet lift norm infer inj bad, certificate H.certificate adm,
    badSource⟩

/-- Reuse the stronger width/resource scan on the translated proof.
A different resource measure of the smaller proof requires its own
comparison theorem to this bound. -/
theorem staticWidth {S : Signature} {D : TransportSource S} {T : Target S}
    {F : SourceTranslation D} {resource width : S.Source → Nat} {bound : Nat → Nat}
    (W : Capability.Resource.StaticWidth T.source resource width bound)
    (adm : SourceAdmissionPreserved D T F) :
    Capability.Resource.StaticWidth D.admitted
      (fun p => resource (F.proof p)) (fun p => width (F.proof p)) bound :=
  ⟨fun p hp => W.upper (F.proof p) (adm p hp)⟩

/-- Width, launch and concrete family-step coverage restrict to translated
proofs, with a specified inclusion of weaker source steps. This does not
replace the separate all-legal-family theorem. -/
theorem resourceReduction {S : Signature} {D : TransportSource S} {T : Target S}
    {F : SourceTranslation D} {family : RuleFamily Nat S.State}
    {resource width : S.Source → Nat} {bound : Nat → Nat}
    {launch : S.Source → S.State}
    {strongStep : S.Source → S.State → S.State → Prop}
    (R : Capability.Reduction.ResourceReduction family T.source resource width bound launch strongStep)
    (adm : SourceAdmissionPreserved D T F)
    (weakStep : D.Proof → S.State → S.State → Prop)
    (steps : ∀ p x y, weakStep p x y → strongStep (F.proof p) x y) :
    Capability.Reduction.ResourceReduction family D.admitted
      (fun p => resource (F.proof p)) (fun p => width (F.proof p)) bound
      (fun p => launch (F.proof p)) weakStep where
  static := staticWidth R.static adm
  launchLegal := fun p hp => R.launchLegal (F.proof p) (adm p hp)
  includes := fun p s t hp hs h => R.includes (F.proof p) s t (adm p hp) hs (steps p t s h)

/-- Local strict labels transport with no claim about equality of ranks
or about cofinality in the stronger ordinal. -/
def rank {S : Signature} {D : TransportSource S} {M : Machine S}
    {F : SourceTranslation D} {P : RuntimePolicy S} {Code : Type}
    {O : Order Code} (R : RankSpec M O) : RankSpec (machine D M F P) O where
  quote := R.quote
  legal := R.legal
  strict := fun p x l y hx hu =>
    R.strict (F.proof p) x (strongLabel l) y hx.2 (update_facts hu).1

/-- A contradiction driver is preserved only if its actual selected step
survives the policy. The translation does not imply that condition. -/
def driver {S : Signature} {D : TransportSource S} {T : Target S} {M : Machine S}
    {F : SourceTranslation D} {P : RuntimePolicy S}
    {fragment : D.Proof → S.Program → Prop}
    (R : DriverSpec T M) (bad : SourceContradictionPreserved D T F)
    (allowed : PolicyDriverRetention D F P R) :
    DriverSpec (target D T F P fragment) (machine D M F P) where
  choose := fun p n => R.choose (F.proof p) n
  selectLabel := fun x => weakLabel (R.selectLabel x)
  runZero := fun p => R.runZero (F.proof p)
  runStep := by
    intro p n hp
    apply update_of_allowed
    · simpa using R.runStep (F.proof p) n (bad p hp)
    · simpa using allowed p n hp

/-- A restricted protocol preserves legal replies at waiting ports exactly
when the stronger reply was retained. This optional stronger law
is not needed for completeness over *restricted* legal replies. -/
theorem legalReply_iff {S : Signature} {D : TransportSource S}
    {T : Target S} {M : Machine S} {F : SourceTranslation D} {P : RuntimePolicy S}
    {fragment : D.Proof → S.Program → Prop}
    (keep : PolicyReplyRetention D T M F P) (p : D.Proof) (x : S.State)
    (port : S.Port) (n : S.Reply) (hx : (machine D M F P).invariant p x)
    (hw : T.waiting (M.view x) port) :
    (target D T F P fragment).legalReply (M.view x) port n ↔
      T.legalReply (M.view x) port n :=
  ⟨fun h => h.1, fun h => ⟨h,keep p x port n hx.1 hx.2 hw h⟩⟩

/-- Transport an existing bound without claiming that it is the
smaller theory's exact ceiling. -/
def retainedBound {S : Signature} {D : TransportSource S} {A : Type}
    (F : SourceTranslation D) (K : CalibrationTarget (S := S) A) :
    CalibrationTarget (S := D.signature) A where
  lt := K.lt
  ceiling := K.ceiling
  attainedBy := fun a p => K.attainedBy a (F.proof p)

def upper {S : Signature} {D : TransportSource S} {A Code : Type}
    {O : Order Code} {K : CalibrationTarget (S := S) A}
    {F : SourceTranslation D} (U : UpperCalibration O K) :
    UpperCalibration O (retainedBound F K) :=
  ⟨U.denote,U.below,U.preserves⟩

/-- If a separately verified cofinality theorem for the restricted
source is supplied, the same ceiling is exact there too. This hypothesis
is substantial and is never inferred by source inclusion. For a different
(smaller) ceiling one supplies a new upper calibration as well. -/
def exactOfCofinality {S : Signature} {D : TransportSource S} {T : Target S}
    {F : SourceTranslation D} {P : RuntimePolicy S}
    {fragment : D.Proof → S.Program → Prop} {A Code : Type}
    {O : Order Code} {K : CalibrationTarget (S := S) A}
    (X : ExactCalibration T O K)
    (adm : SourceAdmissionPreserved D T F)
    (lower : Capability.Calibration.CofinalAttainment
      (target D T F P fragment) (retainedBound F K)) :
    ExactCalibration (target D T F P fragment) O (retainedBound F K) where
  toUpperCalibration := upper X.toUpperCalibration
  excludesLarger := fun a p hp h => X.excludesLarger a (F.proof p) (adm p hp) h
  cofinal := lower

/-- Port-limit certificates retain their exact ordinary comparison data.
All originally legal replies must survive at these ports. -/
def limits {S : Signature} {D : TransportSource S} {T : Target S}
    {M : Machine S} {F : SourceTranslation D} {P : RuntimePolicy S}
    {fragment : D.Proof → S.Program → Prop}
    {Code A : Type} {O : Order Code} {K : CalibrationTarget (S := S) A}
    {R : RankSpec M O} {U : UpperCalibration O K}
    {isLimitPort : S.View → S.Port → Prop} {replyBefore : S.Reply → S.Reply → Prop}
    (L : LimitSpec T M R K U isLimitPort replyBefore)
    (keep : PolicyReplyRetention D T M F P) :
    LimitSpec (target D T F P fragment) (machine D M F P)
      (rank (D := D) (F := F) (P := P) R) (retainedBound F K) (upper U)
      isLimitPort replyBefore where
  child := L.child
  realized := by
    intro p x port n hx hw hl
    obtain ⟨hr,hu,hd⟩ := L.realized (F.proof p) x port n hx.2 hw hl
    have ha := keep p x port n hx.1 hx.2 hw hr
    exact ⟨⟨hr,ha⟩, update_of_allowed hu ha,hd⟩
  increasing := fun p x port m n hx hw hl h =>
    L.increasing (F.proof p) x port m n hx.2 hw hl h
  cofinal := fun p x port a hx hw hl h =>
    L.cofinal (F.proof p) x port a hx.2 hw hl h

/-- Profile data fix both sides and the selected policy. A law witness
cannot silently choose a different analysis of the same theory. -/
structure Selection where
  S : Signature
  D : TransportSource S
  strongTarget : Target S
  strongMachine : Machine S
  translation : SourceTranslation D
  policy : RuntimePolicy S
  fragment : D.Proof → S.Program → Prop

def Selection.weakTarget (s : Selection) : Target s.D.signature :=
  target s.D s.strongTarget s.translation s.policy s.fragment

def Selection.weakMachine (s : Selection) : Machine s.D.signature :=
  machine s.D s.strongMachine s.translation s.policy

abbrev CompilerDictionary (s : Selection) :=
  CompilationSpec s.weakTarget s.weakMachine

abbrev RuntimeDictionary (s : Selection) :=
  CorrespondenceSpec s.weakTarget s.weakMachine

def compileExplicit (s : Selection) (_law : CompilerDictionary s)
    (p : s.D.Proof) : s.S.Program := s.weakMachine.compile p

def compile {key : Adapters.AdapterKey} (profile : Adapters.Profile key Selection)
    [D : Adapters.Provides profile CompilerDictionary] (p : profile.target.D.Proof) :
    profile.target.S.Program := compileExplicit profile.target D.witness p

theorem compile_typed {key : Adapters.AdapterKey} (profile : Adapters.Profile key Selection)
    [D : Adapters.Provides profile CompilerDictionary] (p : profile.target.D.Proof)
    (hp : profile.target.D.admitted p) :
    profile.target.weakTarget.typed p (compile profile p) := (D.witness.total p hp).1

def updateExplicit (s : Selection) (_law : RuntimeDictionary s)
    (x : s.S.State) (l : Label s.D.signature) : Option s.S.State :=
  s.weakMachine.update x l

def update {key : Adapters.AdapterKey} (profile : Adapters.Profile key Selection)
    [D : Adapters.Provides profile RuntimeDictionary]
    (x : profile.target.S.State) (l : Label profile.target.D.signature) :
    Option profile.target.S.State := updateExplicit profile.target D.witness x l

end OrdinalAnalysis.Transport
