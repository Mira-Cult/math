import SourceProofTransport.Lazy.StockLazyUnifiedLiteralBetaWorld

set_option warningAsError true

namespace StockLazyUnifiedFront.ScopeCredit
open RichGentzen RichGentzen.Signed RichGentzen.Internal StockIndexedCutTree
open StockTheoryLeafEnvelope (Root)
open StockLazyUnifiedCell StockLazyUnifiedCommand StockLazyUnifiedPlay
open StockArithmeticTerminal (bad badRoof badPositive badNegative badCons lineValue)
open StockReadyMath (Zig Path rootBeta liftRead)
open StockReadyAll (appendZig reverseZig rigidEq)
open ScopedSem (Objects Stack eval visible)

variable {R : Root} {k : Nat} {hk : 1 < k}

def badEntry (h : Σ C : Frame, {_x : CCmd R k C // badRoof (bracket C) = true}) : BadCfg R k :=
  ⟨h.1,h.2.1,h.2.2⟩

theorem accessible_action {C : Frame} {x : CCmd R k C}
    (a : Action (Code R k) k C) (actual : next hk x = .act a)
    (child : ∀ old : badRoof (bracket C) = true,
      Acc (Earlier hk) ⟨(a.badSuccessor old).1,(a.badSuccessor old).2.1,(a.badSuccessor old).2.2⟩) :
    accessible hk x := by
  intro old
  constructor
  intro b step
  rcases b with ⟨D,b,good⟩
  unfold Earlier at step
  cases step with
  | action p e =>
    cases Result.act.inj (e.symm.trans actual)
    exact child old
  | theory p e pub => rw [actual] at e; cases e
  | guard e pub => rw [actual] at e; cases e

def Future.readAmbient {C D : Frame} {r : Role} {m : Signed} (w : Future C D) (h : Read C r m) : Read D r m :=
  match w with
  | .id _ => h
  | .snoc t row => liftRead (t.readAmbient h) row

theorem Future.neutral_exact {C D : Frame} {r : Role} {m : Signed} (w : Future C D) (h : Read C r m) :
    w.cell (R:=R) (k:=k) (.neutral h) = .neutral (w.readAmbient h) := by
  induction w with
  | id => rfl
  | snoc w row ih =>
    change (w.cell (.neutral h)).lift row = _
    rw [ih]
    rfl

theorem rigid_to_neutral {C : Frame} {r : Role} {a : E} {n : Nat}
    (p : PCore (Code R k) k C a) (q : Read C r (neg a)) (z : Zig rootBeta a a n) :
    coreToNeutral (sourceScopes R k) p q z = emitPosCore (sourceScopes R k) p q := by
  unfold coreToNeutral
  rcases (reverseZig z).toRigid p.rigid with ⟨⟨m,path⟩,floor⟩
  cases path with
  | nil => rfl
  | cons e tail => rw [p.rigid] at e; cases e

theorem pair_on_neutral {C : Frame} {r : Role} {a b : E} {n : Nat}
    (p : CCell R k C (pos a)) (q : CCell R k C (pos b)) (h : Read C r (neg (.conj a b)))
    (z : Zig rootBeta (.conj a b) (.conj a b) n) :
    next hk (.play (.pair p q) (.neutral h) z) =
      .act (.andF a b (newRole C r 0) (newRole C r 1) h
        (samePlay (p.lift ⟨newRole C r 0,neg a⟩) (.neutral ⟨0,rfl⟩))
        (samePlay (q.lift ⟨newRole C r 1,neg b⟩) (.neutral ⟨0,rfl⟩))) := by
  change Result.act (coreToNeutral (sourceScopes R k) (.pair p q) h (appendZig z (.nil _))) = _
  rw [rigid_to_neutral]
  rfl

def runCandidate (ρ : Objects (CoreTests R k)) (σ : Stack (CoreTests R k)) (a : E) : CoreTests R k :=
  (eval (orientedAlgebra R k hk) ρ σ a).2

/-- Seeded neutral negative world is realized by an independent
structural proof on the actual arithmetic bad roof, not by declaring
all contradictory source commands accessible. Conjunction follows
the exact right-priority choice of Action.badSuccessor. -/
theorem neutral_negative_fund (ρ : Objects (CoreTests R k)) (σ : Stack (CoreTests R k)) (a : E) :
    ∀ {C : Frame} {r : Role} (h : Read C r (neg a)),
      CrossNeg (hk:=hk) (runCandidate (hk:=hk) ρ σ a) (.neutral h) := by
  induction a with
  | conj a b left right =>
    intro C r h D w d p admitted n z
    rw [Future.neutral_exact]
    let read := w.readAmbient h
    cases admitted with
    | neutral old =>
      intro roof
      exact False.elim (badPositive roof _ old.mem)
    | core p valid =>
      have same := rigidEq z p.rigid (show rootBeta (.conj a b) = none by rfl)
      subst d
      cases p with
      | pair p q =>
        let L : Row := ⟨newRole D r 0,neg a⟩
        let T : Row := ⟨newRole D r 1,neg b⟩
        let lcmd := samePlay (p.lift L) (.neutral (r:=L.role) ⟨0,rfl⟩)
        let rcmd := samePlay (q.lift T) (.neutral (r:=T.role) ⟨0,rfl⟩)
        apply accessible_action (.andF a b L.role T.role read lcmd rcmd) (pair_on_neutral p q read z)
        intro old
        have choose := badNegative old read.mem
        have hl : CrossPos (hk:=hk) (runCandidate (hk:=hk) ρ σ a) p := valid.1
        have hr : CrossPos (hk:=hk) (runCandidate (hk:=hk) ρ σ b) q := valid.2
        by_cases branch : bad b = true
        · change Acc (Earlier hk) (badEntry ((Action.andF a b L.role T.role read lcmd rcmd).badSuccessor old))
          have equal : (Action.andF a b L.role T.role read lcmd rcmd).badSuccessor old =
              ⟨T::D,⟨rcmd,badCons old branch⟩⟩ := by
            simp only [Action.badSuccessor,dite_eq_left branch]
            rfl
          rw [equal]
          exact (hr (.snoc (.id D) T) (.neutral (r:=T.role) ⟨0,rfl⟩)
            (fun {DB} v {expr} p h {n} z => right (C:=T::D) (r:=T.role) ⟨0,rfl⟩ v p h z) (.nil _)) (badCons old branch)
        · have sided : bad a = true := by
            have S : bad a || bad b = true := choose
            rcases Bool.or_eq_true_iff.mp S with yes | no
            · exact yes
            · exact False.elim (branch no)
          change Acc (Earlier hk) (badEntry ((Action.andF a b L.role T.role read lcmd rcmd).badSuccessor old))
          have equal : (Action.andF a b L.role T.role read lcmd rcmd).badSuccessor old =
              ⟨L::D,⟨lcmd,badCons old sided⟩⟩ := by
            simp only [Action.badSuccessor,dite_eq_right branch]
            rfl
          rw [equal]
          exact (hl (.snoc (.id D) L) (.neutral (r:=L.role) ⟨0,rfl⟩)
            (fun {DB} v {expr} p h {n} z => left (C:=L::D) (r:=L.role) ⟨0,rfl⟩ v p h z) (.nil _)) (badCons old sided)
  | eq x y =>
    intro C r h D w d p admitted n z old
    let read := w.readAmbient h
    have different := badNegative old read.mem
    cases admitted with
    | neutral source => exact False.elim (badPositive old _ source.mem)
    | core p valid =>
      have same := rigidEq z p.rigid (show rootBeta (.eq x y) = none by rfl)
      subst d
      cases p with
      | line l =>
        have exact := lineValue (badPositive old) l.erase l.erase_check
        rw [l.erase_ends] at exact
        have ne : StockArithmeticTerminal.value x ≠ StockArithmeticTerminal.value y := of_decide_eq_true different
        exact False.elim (ne exact)
  | bot =>
    intro C r h D w d p admitted n z old
    cases admitted with
    | neutral source => exact False.elim (badPositive old _ source.mem)
    | core p valid => exact False.elim valid
  | _ =>
    intro C r h D w d p admitted n z old
    have impossible := badNegative old (w.readAmbient h).mem
    cases impossible

def signCandidate (ρ : Objects (CoreTests R k)) (σ : Stack (CoreTests R k)) : Signed → CoreTests R k
  | .pos a | .neg a => runCandidate (hk:=hk) ρ σ a

def neutralOccurrence (ρ : Objects (CoreTests R k)) (σ : Stack (CoreTests R k))
    {C : Frame} {r : Role} {s : Signed} (read : Read C r s) : Occurrence (R:=R) (.neutral read) hk where
  candidate := signCandidate (hk:=hk) ρ σ s
  realizes := by
    cases s with
    | pos a => exact crossBase_positive (.neutral read)
    | neg a => exact neutral_negative_fund ρ σ a read

/-- Construction of the actual initial Env.seed proof world. For an
actual bad roof, each operative old negative row uses the preceding
structural theorem. The seed is not an assumption of accessibility. -/
def seedWorld (ρ : Objects (CoreTests R k)) (σ : Stack (CoreTests R k)) (C : Frame) :
    OccurrenceEnv hk (Env.seed (Code:=Code R k) (k:=k) C) :=
  match C with
  | [] => .nil
  | r::C => .cons (neutralOccurrence ρ σ ⟨0,rfl⟩) ((seedWorld ρ σ C).lift r)

theorem OccurrenceEnv.lift_read_candidate {C F : Frame} {r : Role} {m : Signed}
    {g : Env (Code R k) k C F} (w : OccurrenceEnv hk g) (q : Read F r m) (row : Row) :
    ((w.lift row).read q).candidate = (w.read q).candidate := by
  cases w with
  | nil =>
    have h := q.hit
    simp at h
  | @cons F head p g here tail =>
    rcases q with ⟨i,hit⟩
    cases i with
    | zero =>
      have eq : head = ⟨r,m⟩ := Option.some.inj hit
      cases eq
      rfl
    | succ i => exact lift_read_candidate tail ⟨i,hit⟩ row
termination_by structural w

theorem seed_exact_port (ρ : Objects (CoreTests R k)) (σ : Stack (CoreTests R k))
    {C : Frame} {r : Role} {s : Signed} (q : Read C r s) :
    ((seedWorld (hk:=hk) ρ σ C).read q).candidate = signCandidate (hk:=hk) ρ σ s := by
  induction C with
  | nil =>
    have h := q.hit
    simp at h
  | cons row C ih =>
    rcases q with ⟨i,hit⟩
    cases i with
    | zero =>
      have eq : row = ⟨r,s⟩ := Option.some.inj hit
      cases eq
      rfl
    | succ i =>
      change (((seedWorld (hk:=hk) ρ σ C).lift row).read ⟨i,hit⟩).candidate = _
      rw [OccurrenceEnv.lift_read_candidate]
      exact ih ⟨i,hit⟩

#print axioms neutral_negative_fund
#print axioms seedWorld
#print axioms seed_exact_port
end StockLazyUnifiedFront.ScopeCredit

