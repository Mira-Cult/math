import NativeSemanticCNF
namespace NativeLazyReceipt.Semantic
set_option maxHeartbeats 1000000

abbrev ComputeResult (M : Carrier) (q : Actor) (t : NTerm) :=
  {z : NTerm // M z ∧ F M q.1 q.2 t z}

/-- Actual total evaluator, recursion on actual actor accessibility
    and structurally on the input tree; no Classical.choose and no
    rank function supplied to the executable body. -/
def computeBody {M : Carrier} [DecidablePred M] (hd : Down M) (q : Actor)
    (rec : ∀ p, Step M p q → ∀ t : NTerm, M t → ComputeResult M p t) :
    ∀ t : NTerm, M t → ComputeResult M q t
  | .leaf, ht =>
    if ha : M (actorRoot q) then ⟨actorRoot q,ha,.leaf ha⟩
    else ⟨.leaf,ht,.inactive ha⟩
  | .pair x y, ht =>
    if ha : M (actorRoot q) then
      let ux := computeBody hd q rec x (hd x y ht).1
      let vy := computeBody hd q rec y (hd x y ht).2
      let p : Actor := (ux.val,vy.val)
      let hp : Step M p q :=
        ⟨ha,x,y,(hd x y ht).1,(hd x y ht).2,ux.property.2,vy.property.2⟩
      let z := rec p hp (actorRoot q) ha
      ⟨z.val,z.property.1,.node ha ux.property.2 vy.property.2 z.property.2⟩
    else ⟨.pair x y,ht,.inactive ha⟩
termination_by structural t => t

def F.compute {M : Carrier} [DecidablePred M] (G : Good M) (q : Actor)
    (t : NTerm) (ht : M t) : ComputeResult M q t :=
  G.wf.fix (fun p rec => computeBody G.down p rec) q t ht

theorem F.compute_eq {M : Carrier} [DecidablePred M] (G : Good M) (q : Actor)
    (t : NTerm) (ht : M t) {z : NTerm} (h : F M q.1 q.2 t z) :
    (F.compute G q t ht).val = z :=
  F.det (F.compute G q t ht).property.2 h

def fairOperandExec (M : Carrier) [DecidablePred M] (i : Nat) : Actor :=
  if M (fairActor i).1 ∧ M (fairActor i).2 then fairActor i else (.leaf,.leaf)

theorem fairOperandExec_eq {M : Carrier} [DecidablePred M] (i : Nat) :
    fairOperandExec M i = fairOperand M i := by
  classical
  unfold fairOperandExec fairOperand
  split <;> simp_all

def canonicalChildExec {M : Carrier} [DecidablePred M] (G : Good M) (q : Actor) (i : Nat) : Actor :=
  let h := fairOperand_member G i
  let e := fairOperandExec_eq (M:=M) i
  let p := fairOperandExec M i
  have h' : M p.1 ∧ M p.2 := by
    change M (fairOperandExec M i).1 ∧ M (fairOperandExec M i).2
    rw [e]
    exact h
  ((F.compute G q p.1 h'.1).val,(F.compute G q p.2 h'.2).val)

theorem canonicalChildExec_eq {M : Carrier} [DecidablePred M] (G : Good M) (q : Actor) (i : Nat) :
    canonicalChildExec G q i = canonicalChild G q i := by
  unfold canonicalChildExec canonicalChild
  have h := fairOperand_member G i
  have e := fairOperandExec_eq (M:=M) i
  apply Prod.ext
  · apply F.compute_eq
    rw [e]
    exact (Classical.choose_spec (F.total G.down G.wf q (fairOperand M i).1 h.1)).1
  · apply F.compute_eq
    rw [e]
    exact (Classical.choose_spec (F.total G.down G.wf q (fairOperand M i).2 h.2)).1

theorem canonicalChildExec_step {M : Carrier} [DecidablePred M] (G : Good M)
    (q : Actor) (h : M (actorRoot q)) (i : Nat) :
    Step M (canonicalChildExec G q i) q := by
  rw [canonicalChildExec_eq]
  exact canonicalChild_step G q h i

theorem canonicalChildExec_fair {M : Carrier} [DecidablePred M] (G : Good M)
    (q p : Actor) (h : Step M p q) (start : Nat) :
    ∃ i, start≤i ∧ canonicalChildExec G q i=p := by
  obtain ⟨i,hi,e⟩ := canonicalChild_fair G q p h start
  exact ⟨i,hi,(canonicalChildExec_eq G q i).trans e⟩


inductive FTrace where
  | inactive
  | leaf
  | node (left right reentry : FTrace)
  deriving Repr

def verifyTrace (M : Carrier) [DecidablePred M] (a b t : NTerm) : FTrace → Option NTerm
  | .inactive => if M (.pair a b) then none else some t
  | .leaf =>
    match t with
    | .leaf => if M (.pair a b) then some (.pair a b) else none
    | .pair _ _ => none
  | .node l r e =>
    if M (.pair a b) then
      match t with
      | .leaf => none
      | .pair x y => do
        let u ← verifyTrace M a b x l
        let v ← verifyTrace M a b y r
        verifyTrace M u v (.pair a b) e
    else none
termination_by structural h => h

theorem verifyTrace_sound {M : Carrier} [DecidablePred M] {a b t z : NTerm}
    {code : FTrace} (h : verifyTrace M a b t code = some z) : F M a b t z := by
  induction code generalizing a b t z with
  | inactive =>
    simp only [verifyTrace] at h
    split at h
    · contradiction
    · have eq := Option.some.inj h
      subst_vars
      exact .inactive (by assumption)
  | leaf =>
    cases t with
    | pair x y => simp [verifyTrace] at h
    | leaf =>
      simp only [verifyTrace] at h
      split at h
      · have eq := Option.some.inj h
        subst_vars
        exact .leaf (by assumption)
      · contradiction
  | node l r e il ir ie =>
    simp only [verifyTrace] at h
    split at h
    · rename_i ha
      cases t with
      | leaf => contradiction
      | pair x y =>
        simp only [Option.bind_eq_bind] at h
        cases hl : verifyTrace M a b x l with
        | none => simp [hl] at h
        | some u =>
          cases hr : verifyTrace M a b y r with
          | none => simp [hl,hr] at h
          | some v =>
            simp [hl,hr] at h
            exact .node ha (il hl) (ir hr) (ie h)
    · contradiction

structure TraceResult (M : Carrier) [DecidablePred M] (q : Actor) (t : NTerm) where
  out : NTerm
  trace : FTrace
  member : M out
  receipt : F M q.1 q.2 t out
  checked : verifyTrace M q.1 q.2 t trace = some out

def traceBody {M : Carrier} [DecidablePred M] (hd : Down M) (q : Actor)
    (rec : ∀ p, Step M p q → ∀ t : NTerm, M t → TraceResult M p t) :
    ∀ t : NTerm, M t → TraceResult M q t
  | .leaf, ht =>
    if ha : M (actorRoot q) then
      ⟨actorRoot q,.leaf,ha,.leaf ha,by simp [verifyTrace,actorRoot] at ha ⊢; simp [ha]⟩
    else
      ⟨.leaf,.inactive,ht,.inactive ha,by simp [verifyTrace,actorRoot] at ha ⊢; simp [ha]⟩
  | .pair x y, ht =>
    if ha : M (actorRoot q) then
      let ux := traceBody hd q rec x (hd x y ht).1
      let vy := traceBody hd q rec y (hd x y ht).2
      let p : Actor := (ux.out,vy.out)
      let hp : Step M p q := ⟨ha,x,y,(hd x y ht).1,(hd x y ht).2,ux.receipt,vy.receipt⟩
      let z := rec p hp (actorRoot q) ha
      ⟨z.out,.node ux.trace vy.trace z.trace,z.member,.node ha ux.receipt vy.receipt z.receipt,
        by
          have hact : M (.pair q.1 q.2) := ha
          simp [verifyTrace,hact,ux.checked,vy.checked]
          exact z.checked⟩
    else
      ⟨.pair x y,.inactive,ht,.inactive ha,by simp [verifyTrace,actorRoot] at ha ⊢; simp [ha]⟩
termination_by structural t => t

def F.computeTrace {M : Carrier} [DecidablePred M] (G : Good M) (q : Actor)
    (t : NTerm) (ht : M t) : TraceResult M q t :=
  G.wf.fix (fun p rec => traceBody G.down p rec) q t ht

/-- A genuine finite-input lazy descriptor. The union branch is
    queried only at the fixed structural size bound. -/
inductive Desc where
  | base
  | lift : Desc → NTerm → Desc
  | union : (Nat → Desc) → Desc

def Desc.member : Desc → NTerm → Bool
  | .base,t => decide (t=.leaf)
  | .lift old t,w => old.member (project (.pair t .leaf) w)
  | .union stages,w => (stages (leaves w)).member w
termination_by structural d _ => d

def Desc.sem (D : Desc) : Carrier := fun t => D.member t = true

instance (D : Desc) : DecidablePred D.sem := fun t => inferInstanceAs (Decidable (D.member t=true))

end NativeLazyReceipt.Semantic

#print axioms NativeLazyReceipt.Semantic.F.compute_eq
#print axioms NativeLazyReceipt.Semantic.verifyTrace_sound
#print axioms NativeLazyReceipt.Semantic.canonicalChildExec_fair
#print axioms NativeLazyReceipt.Semantic.F.computeTrace

