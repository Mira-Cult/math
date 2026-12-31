import ParameterFreeReaders.BuchholzRawAccessibility

namespace ParameterFreeReaders.Buchholz

/-- An actual exposed head of a source proof calculus. Premise selectors
are defined by the source calculus, not by the majorization witness. -/
inductive SourceHead (H : Type) where
  | axiom
  | repetition (child : H)
  | ordinary (premise : Nat → Option H)
  | high (μ : Nat) (special : H) (eligible : H → Prop) (premise : H → H)

theorem successorCall {a b : Term} (h : a=successorTerm b) : RawCalls b a := by
  subst a
  apply Relation.TransGen.single
  refine ⟨.num 0,?_,Or.inl (successorBranch b).symm⟩
  rw [successorDomain]
  rfl

theorem highCall {a : Term} {μ : Nat} (hd : fundDomain a=.high μ)
    {u : Term} (hu : ∃ c, u=D μ c) : RawCalls u a := by
  have h : (fundDomain a).admits (.high u) := by rw [hd]; exact hu
  exact actualHighInputCall h hd

theorem highBranchCall {a : Term} {μ : Nat} (hd : fundDomain a=.high μ)
    {u : Term} (hu : ∃ c,u=D μ c) : RawCalls (fundBranch a (.high u)) a := by
  have h : (fundDomain a).admits (.high u) := by rw [hd]; exact hu
  exact actualBranchCall h

/-- One layer of the effective majorization witness. W ranges only over
proper subcalls, including high inputs. In particular the negative
occurrence of W in the high operation is at a strictly smaller term. -/
inductive MajorizerLayer (H : Type) (head : H → SourceHead H)
    (a : Term) (W : ∀ b, RawCalls b a → H → Type) : H → Type where
  | axiom (h : H) (actual : head h=.axiom) (nonzero : a≠.zero) :
      MajorizerLayer H head a W h
  | weaken (h : H) (b : Term) (p : RestrictedPath a b) (hp : p.indices≠[])
      (next : W b (p.rawCalls hp) h) : MajorizerLayer H head a W h
  | repetition (h q : H) (actual : head h=.repetition q)
      (b : Term) (p : RestrictedPath a b) (hp : p.indices≠[])
      (next : W b (p.rawCalls hp) q) : MajorizerLayer H head a W h
  | ordinary (h : H) (premise : Nat → Option H) (actual : head h=.ordinary premise)
      (b : Term) (hb : b≠.zero) (shape : a=successorTerm b)
      (nonempty : ∃ n q, premise n=some q)
      (children : ∀ n q, premise n=some q → W b (successorCall shape) q) :
      MajorizerLayer H head a W h
  | high (h : H) (μ : Nat) (special : H) (eligible : H → Prop) (premise : H → H)
      (actual : head h=.high μ special eligible premise)
      (domain : fundDomain a=.high μ)
      (specialChild : ∀ u (hu : ∃ c,u=D μ c),
        W (fundBranch a (.high u)) (highBranchCall domain hu) special)
      (genuineChild : ∀ u (hu : ∃ c,u=D μ c) q, eligible q →
        W u (highCall domain hu) q →
        W (fundBranch a (.high u)) (highBranchCall domain hu) (premise q)) :
      MajorizerLayer H head a W h

/-- Effective Good witnesses can be formed using the actual well-founded
raw subcall relation, rather than an assumed abstract tree-rank measure. -/
def Majorizer (H : Type) (head : H → SourceHead H) : Term → H → Type :=
  rawCallsWellFounded.fix (fun a rec => MajorizerLayer H head a rec)

theorem majorizerUnfold (H : Type) (head : H → SourceHead H) (a : Term) :
    Majorizer H head a =
      MajorizerLayer H head a (fun b _ => Majorizer H head b) := by
  unfold Majorizer
  rw [WellFounded.fix_eq]

def majorizerView {H : Type} {head : H → SourceHead H} {a : Term} {h : H}
    (w : Majorizer H head a h) :
    MajorizerLayer H head a (fun b _ => Majorizer H head b) h :=
  cast (congrFun (majorizerUnfold H head a) h) w

def majorizerBuild {H : Type} {head : H → SourceHead H} {a : Term} {h : H}
    (w : MajorizerLayer H head a (fun b _ => Majorizer H head b) h) :
    Majorizer H head a h :=
  cast (congrFun (majorizerUnfold H head a) h).symm w

theorem majorizerViewBuild {H : Type} {head : H → SourceHead H} {a : Term} {h : H}
    (w : MajorizerLayer H head a (fun b _ => Majorizer H head b) h) :
    majorizerView (majorizerBuild w)=w := by
  simp [majorizerView,majorizerBuild]

def MajorizerLayer.actualHead {H : Type} {head : H → SourceHead H}
    {a : Term} {W : ∀ b, RawCalls b a → H → Type} {h : H} :
    MajorizerLayer H head a W h → Prop
  | .weaken .. => False
  | _ => True

structure StrippedMajorizer (H : Type) (head : H → SourceHead H) (a : Term) (h : H) where
  b : Term
  path : RestrictedPath a b
  layer : MajorizerLayer H head b (fun c _ => Majorizer H head c) h
  actual : layer.actualHead

/-- Same-proof weakening is stripped by actual raw-subcall recursion.
The returned proof head is not a weakening, and the concrete path to
its smaller majorizer is retained. Repetition is not stripped. -/
def stripWeakening (H : Type) (head : H → SourceHead H) :
    (a : Term) → (h : H) → Majorizer H head a h → StrippedMajorizer H head a h :=
  rawCallsWellFounded.fix fun a rec h w =>
    match majorizerView w with
    | .weaken _ b p hp next =>
      let q := rec b (p.rawCalls hp) h next
      ⟨q.b,p.join q.path,q.layer,q.actual⟩
    | .axiom _ eq nz => ⟨a,.same a,.axiom h eq nz,trivial⟩
    | .repetition _ q eq b p hp next =>
      ⟨a,.same a,.repetition h q eq b p hp next,trivial⟩
    | .ordinary _ premise eq b hb shape ne children =>
      ⟨a,.same a,.ordinary h premise eq b hb shape ne children,trivial⟩
    | .high _ μ special eligible premise eq dom specialChild genuineChild =>
      ⟨a,.same a,.high h μ special eligible premise eq dom specialChild genuineChild,trivial⟩

/-- The proof argument of the successor-majorizer case is an actual
single admitted restricted step. -/
def successorRestricted (b : Term) : RestrictedStep (successorTerm b) b where
  index := .num 0
  admitted := by rw [successorDomain]; rfl
  highFixed μ h := by rw [successorDomain] at h; cases h
  target := successorBranch b

def successorPath {a b : Term} (shape : a=successorTerm b) :
    RestrictedPath a b := shape.symm ▸ .step (successorRestricted b) (.same _)

theorem successorPathNonempty {a b : Term} (shape : a=successorTerm b) :
    (successorPath shape).indices≠[] := by
  subst a
  simp [successorPath,RestrictedPath.indices]

theorem pathJoinIndices {a b c : Term} (p : RestrictedPath a b) (q : RestrictedPath b c) :
    (p.join q).indices=p.indices++q.indices := by
  induction p with
  | same => rfl
  | step s p ih => simp [RestrictedPath.join,RestrictedPath.indices,ih]

structure ActualMajorizerChild (H : Type) (head : H → SourceHead H) (a : Term) (q : H) where
  b : Term
  path : RestrictedPath a b
  nonempty : path.indices≠[]
  witness : Majorizer H head b q

/-- A literal repetition child of the source head is reached by at
least one actual restricted branch, including any stripped weakening. -/
def repetitionChild {H : Type} {head : H → SourceHead H} {a : Term} {h q : H}
    (eq : head h=.repetition q) (w : Majorizer H head a h) :
    ActualMajorizerChild H head a q := by
  let s := stripWeakening H head a h w
  cases hv : s.layer with
  | «axiom» eq' _ => rw [eq] at eq'; cases eq'
  | weaken b p hp next =>
    have ha := s.actual
    rw [hv] at ha
    exact False.elim ha
  | repetition q' eq' b p hp next =>
    rw [eq] at eq'
    have e : q=q' := SourceHead.repetition.inj eq'
    subst q'
    refine ⟨b,s.path.join p,?_,next⟩
    rw [pathJoinIndices]
    intro hh
    exact hp ((List.append_eq_nil_iff.mp hh).2)
  | ordinary premise eq' b hb shape ne children => rw [eq] at eq'; cases eq'
  | high μ special eligible premise eq' dom sp ge => rw [eq] at eq'; cases eq'

/-- For an actual ordinary child the returned path includes the single
successor decrement after stripping weakening. -/
def ordinaryChild {H : Type} {head : H → SourceHead H} {a : Term} {h q : H}
    {premise : Nat → Option H} (eq : head h=.ordinary premise)
    (n : Nat) (hn : premise n=some q) (w : Majorizer H head a h) :
    ActualMajorizerChild H head a q := by
  let s := stripWeakening H head a h w
  cases hv : s.layer with
  | «axiom» eq' _ => rw [eq] at eq'; cases eq'
  | weaken b p hp next =>
    have ha := s.actual
    rw [hv] at ha
    exact False.elim ha
  | repetition q' eq' b p hp next => rw [eq] at eq'; cases eq'
  | ordinary premise' eq' b hb shape ne children =>
    rw [eq] at eq'
    have e : premise=premise' := SourceHead.ordinary.inj eq'
    subst premise'
    let p := successorPath shape
    refine ⟨b,s.path.join p,?_,children n q hn⟩
    rw [pathJoinIndices]
    intro hh
    exact successorPathNonempty shape ((List.append_eq_nil_iff.mp hh).2)
  | high μ special eligible premise eq' dom sp ge => rw [eq] at eq'; cases eq'

theorem ActualMajorizerChild.strict {H : Type} {head : H → SourceHead H}
    {a : Term} {q : H} (w : ActualMajorizerChild H head a q) : LT w.b a :=
  w.path.strictOfNonempty w.nonempty

#print axioms stripWeakening
#print axioms repetitionChild
#print axioms ordinaryChild
#print axioms majorizerUnfold
#print axioms majorizerViewBuild

end ParameterFreeReaders.Buchholz
