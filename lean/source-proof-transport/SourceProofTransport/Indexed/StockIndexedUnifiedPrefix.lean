import SourceProofTransport.Indexed.StockIndexedUnifiedBoundaries

set_option warningAsError true
set_option autoImplicit false

namespace StockIndexedUnifiedPrefix
open Z3Source StockIndexedCutTree
open StockTheoryLeafEnvelope (Root)
open StockLazyUnifiedCommand (Cmd)
open StockLazyUnifiedPlay (Action)
open StockLazyUnifiedFront (Code Pending Guard Mount Result next)
open StockLazyUnifiedCell (Env)
open StockIndexedUnifiedBoundaries (MatKey MatReply guardKey)
open StockIndexedUnifiedFrontend23 (Pending.key resume)
open TypedPartialObservation

structure State (R : Root) (k : Nat) where
  ambient : Frame
  cmd : Cmd (Code R k) k ambient
  turns : List Bool

inductive Stop (R : Root) (k : Nat) where
  | cutoff : State R k → Stop R k
  | output (s : State R k) : Action (Code R k) k s.ambient → Stop R k
  | unsupported (s : State R k) {F D : Frame} :
      StockLazyShellLocal.Handle R k F → Mount k F D → Env (Code R k) k s.ambient D → Stop R k

/-- A fork choice follows an actual ordered child, and is consumed only at
a fork. The suspended sibling is not consulted. No choice means stop at
the observed fork, not a failure or a default descent. -/
def follow {R : Root} {k : Nat} {C : Frame} :
    Action (Code R k) k C → List Bool → Option (State R k)
  | .go c, turns => some ⟨C,c,turns⟩
  | .andT _ _ _ _ _ c, turns => some ⟨_,c,turns⟩
  | .andF _ _ _ _ _ l r, b::turns =>
      if b then some ⟨_,r,turns⟩ else some ⟨_,l,turns⟩
  | .fresh _ _ _ _ _ _ c, turns => some ⟨_,c,turns⟩
  | .betaT _ _ _ _ _ c, turns => some ⟨_,c,turns⟩
  | .betaF _ _ _ _ _ c, turns => some ⟨_,c,turns⟩
  | .notT _ _ _ c, turns => some ⟨_,c,turns⟩
  | .notF _ _ _ c, turns => some ⟨_,c,turns⟩
  | .allT _ _ _ _ _ _ c, turns => some ⟨_,c,turns⟩
  | _,_ => none

/-- Mathematical observation of one selected finite prefix. This calls
the real typed step function. Material reads use only the selected
current port and reinstall its original environment, not a realization. -/
def drive {R : Root} {k : Nat} (hk : 1 < k) :
    Nat → State R k → Script (MatReply (R:=R) (k:=k)) (Stop R k)
  | 0,s => .ret (.cutoff s)
  | n+1,s =>
    match next hk s.cmd with
    | .act a =>
        match follow a s.turns with
        | some t => drive hk n t
        | none => .ret (.output s a)
    | .pending p =>
        .ask (.leaf (Pending.key p)) (fun b => drive hk n ⟨s.ambient,StockIndexedUnifiedFrontend23.resume p b,s.turns⟩)
    | .guard g m e =>
        .ask (guardKey g) (fun b => drive hk n ⟨s.ambient,.exec (m.install (.ready b)) e,s.turns⟩)
    | .uncompiled h m e => .ret (.unsupported s h m e)

inductive Edge {R : Root} {k : Nat} (hk : 1 < k) (v : Valuation (MatReply (R:=R) (k:=k))) :
    State R k → State R k → Prop where
  | action {s t : State R k} (a : Action (Code R k) k s.ambient) :
      next hk s.cmd = .act a → follow a s.turns = some t → Edge hk v s t
  | leaf {s : State R k} (p : Pending R k s.ambient) (b : MatReply (.leaf (Pending.key p))) :
      next hk s.cmd = .pending p → v (.leaf (Pending.key p)) = some b →
        Edge hk v s ⟨s.ambient,StockIndexedUnifiedFrontend23.resume p b,s.turns⟩
  | guard {s : State R k} {F D : Frame} (g : Guard R k F) (m : Mount k F D)
      (e : Env (Code R k) k s.ambient D) (b : MatReply (guardKey g)) :
      next hk s.cmd = .guard g m e → v (guardKey g) = some b →
        Edge hk v s ⟨s.ambient,.exec (m.install (.ready b)) e,s.turns⟩

inductive Reached {R : Root} {k : Nat} (hk : 1 < k) (v : Valuation (MatReply (R:=R) (k:=k))) :
    Nat → State R k → State R k → Prop where
  | here (s : State R k) : Reached hk v 0 s s
  | step {n : Nat} {s t u : State R k} :
      Edge hk v s t → Reached hk v n t u → Reached hk v (n+1) s u

inductive Selected {R : Root} {k : Nat} (hk : 1 < k) (s : State R k) : MatKey R k → Prop where
  | leaf (p : Pending R k s.ambient) : next hk s.cmd = .pending p → Selected hk s (.leaf (Pending.key p))
  | guard {F D : Frame} (g : Guard R k F) (m : Mount k F D) (e : Env (Code R k) k s.ambient D) :
      next hk s.cmd = .guard g m e → Selected hk s (guardKey g)

theorem drivePendingReach {R : Root} {k : Nat} (hk : 1 < k)
    (v : Valuation (MatReply (R:=R) (k:=k))) (fuel : Nat) (s : State R k) {q : MatKey R k}
    {tail : MatReply q → Script (MatReply (R:=R) (k:=k)) (Stop R k)}
    (wait : (run v (drive hk fuel s)).out = .pending q tail) :
    ∃ n t, n < fuel ∧ Reached hk v n s t ∧ Selected hk t q ∧ v q = none := by
  induction fuel generalizing s with
  | zero => simp [drive,run] at wait
  | succ fuel ih =>
    cases e : next hk s.cmd with
    | uncompiled _ _ _ => simp [drive,e,run] at wait
    | act a =>
      cases f : follow a s.turns with
      | none => simp [drive,e,f,run] at wait
      | some t =>
        have nWait := wait
        simp only [drive,e,f] at nWait
        obtain ⟨n,d,short,reach,need,empty⟩ := ih t nWait
        exact ⟨n+1,d,Nat.succ_lt_succ short,.step (.action a e f) reach,need,empty⟩
    | pending p =>
      cases read : v (.leaf (Pending.key p)) with
      | none =>
        simp only [drive,e,run,read] at wait
        cases wait
        exact ⟨0,s,Nat.zero_lt_succ _,.here s,.leaf p e,read⟩
      | some b =>
        simp only [drive,e,run,read,push] at wait
        obtain ⟨n,d,short,reach,need,empty⟩ := ih _ wait
        exact ⟨n+1,d,Nat.succ_lt_succ short,.step (.leaf p b e read) reach,need,empty⟩
    | guard g m env =>
      cases read : v (guardKey g) with
      | none =>
        simp only [drive,e,run,read] at wait
        cases wait
        exact ⟨0,s,Nat.zero_lt_succ _,.here s,.guard g m env e,read⟩
      | some b =>
        simp only [drive,e,run,read,push] at wait
        obtain ⟨n,d,short,reach,need,empty⟩ := ih _ wait
        exact ⟨n+1,d,Nat.succ_lt_succ short,.step (.guard g m env b e read) reach,need,empty⟩

theorem selectedLeafOriginal {R : Root} {k : Nat} (hk : 1 < k) (s : State R k)
    (q : StockIndexedNegativeObservation.Key R k) (sel : Selected hk s (.leaf q)) :
    ∃ m : StockIndexedUnifiedObservation.Mount (Code R k) k,
      StockIndexedUnifiedObservation.fromCmd s.cmd = some m ∧
      StockIndexedUnifiedFrontend23.Code.origin m.code = some q := by
  cases sel with
  | leaf p found =>
    rcases s with ⟨C,c,turns⟩
    cases c with
    | exec code g =>
      exact ⟨⟨C,_,code,g⟩,rfl,(StockIndexedUnifiedFrontend23.pendingOwnsSource hk ⟨C,_,code,g⟩ p found).1⟩
    | play p q z => simp [next] at found
    | arith d g j => simp [next] at found
    | retLine d j => simp [next] at found

theorem driveRecordedReach {R : Root} {k : Nat} (hk : 1 < k)
    (v : Valuation (MatReply (R:=R) (k:=k))) (fuel : Nat) (s : State R k)
    (entry : Entry (MatReply (R:=R) (k:=k)))
    (seen : entry ∈ (run v (drive hk fuel s)).support) :
    ∃ n t, n < fuel ∧ Reached hk v n s t ∧ Selected hk t entry.1 ∧ v entry.1 = some entry.2 := by
  induction fuel generalizing s with
  | zero => simp [drive,run] at seen
  | succ fuel ih =>
    cases e : next hk s.cmd with
    | uncompiled _ _ _ => simp [drive,e,run] at seen
    | act a =>
      cases f : follow a s.turns with
      | none => simp [drive,e,f,run] at seen
      | some t =>
        simp only [drive,e,f] at seen
        obtain ⟨n,d,short,reach,need,read⟩ := ih t seen
        exact ⟨n+1,d,Nat.succ_lt_succ short,.step (.action a e f) reach,need,read⟩
    | pending p =>
      cases read : v (.leaf (Pending.key p)) with
      | none => simp [drive,e,run,read] at seen
      | some b =>
        simp only [drive,e,run,read,push,List.mem_cons] at seen
        rcases seen with seen | seen
        · subst entry
          exact ⟨0,s,Nat.zero_lt_succ _,.here s,.leaf p e,read⟩
        · obtain ⟨n,d,short,reach,need,answer⟩ := ih _ seen
          exact ⟨n+1,d,Nat.succ_lt_succ short,.step (.leaf p b e read) reach,need,answer⟩
    | guard g m env =>
      cases read : v (guardKey g) with
      | none => simp [drive,e,run,read] at seen
      | some b =>
        simp only [drive,e,run,read,push,List.mem_cons] at seen
        rcases seen with seen | seen
        · subst entry
          exact ⟨0,s,Nat.zero_lt_succ _,.here s,.guard g m env e,read⟩
        · obtain ⟨n,d,short,reach,need,answer⟩ := ih _ seen
          exact ⟨n+1,d,Nat.succ_lt_succ short,.step (.guard g m env b e read) reach,need,answer⟩

theorem selectedGuardOriginal {R : Root} {k : Nat} (hk : 1 < k) (s : State R k)
    (F : Frame) (req : StockLogicalInput23.GuardRequest)
    (sel : Selected hk s (.guard F req)) :
    ∃ (g : Guard R k F) (D : Frame) (m : Mount k F D) (e : Env (Code R k) k s.ambient D),
      next hk s.cmd = .guard g m e ∧ g.sealed.guard = some req ∧
      StockIndexedCutTree.bracket F = req.goal := by
  cases sel with
  | guard g m e found =>
    exact ⟨g,_,m,e,found,g.aperture.original,(congrArg StockIndexedCutTree.bracket g.live).symm.trans g.aperture.exactRoof⟩

theorem sourcePrefixLocality {R : Root} {k : Nat} (hk : 1 < k) (fuel : Nat) (s : State R k)
    (old new : Valuation (MatReply (R:=R) (k:=k)))
    (same : agrees new (run old (drive hk fuel s)).support) :
    run new (drive hk fuel s) = TypedPartialObservation.resume new (run old (drive hk fuel s)) :=
  exactLocality old new _ same

#print axioms drivePendingReach
#print axioms selectedLeafOriginal
#print axioms driveRecordedReach
#print axioms selectedGuardOriginal
#print axioms sourcePrefixLocality
end StockIndexedUnifiedPrefix
