import SourceProofTransport.Indexed.StockIndexedUnifiedPrefix

set_option warningAsError true
set_option autoImplicit false

namespace StockIndexedUnifiedPrefixBridge
open Z3Source StockIndexedCutTree
open StockTheoryLeafEnvelope (Root asRule Rule)
open StockLazyShellLocal (Handle Leaf)
open StockLazyUnifiedCommand (Cmd)
open StockLazyUnifiedFront (Code next Pending Mount)
open StockLazyUnifiedCell (Env)
open StockIndexedUnifiedBoundaries (MatKey MatReply)
open StockIndexedUnifiedPrefix
open TypedPartialObservation

/-- An actual typed reachable source prefix can be peeled from the observer
without reselecting any consumed material. The same recorded material
prefix is valid for every remaining finite fuel, including zero. -/
theorem runPastReached {R : Root} {k : Nat} (hk : 1 < k)
    (v : Valuation (MatReply (R:=R) (k:=k))) {n : Nat} {s t : State R k}
    (actual : Reached hk v n s t) :
    ∃ taken : List (Entry (MatReply (R:=R) (k:=k))),
      agrees v taken ∧ ∀ extra : Nat, run v (drive hk (n+extra) s) =
        ⟨taken ++ (run v (drive hk extra t)).support,(run v (drive hk extra t)).out⟩ := by
  induction actual with
  | here s =>
    refine ⟨[],by simp [agrees],?_⟩
    intro extra
    simp
  | step step _ ih =>
    obtain ⟨xs,agree,rest⟩ := ih
    cases step with
    | action a e branch =>
      refine ⟨xs,agree,?_⟩
      intro extra
      rw [Nat.succ_add]
      simp only [drive,e,branch]
      exact rest extra
    | leaf p b e issued =>
      refine ⟨⟨.leaf (StockIndexedUnifiedFrontend23.Pending.key p),b⟩::xs,?_ ,?_⟩
      · intro entry mem
        rcases List.mem_cons.mp mem with x | x
        · subst entry; exact issued
        · exact agree entry x
      · intro extra
        rw [Nat.succ_add]
        simp only [drive,e,run,issued]
        rw [rest extra]
        rfl
    | guard g m env b e issued =>
      refine ⟨⟨StockIndexedUnifiedBoundaries.guardKey g,b⟩::xs,?_ ,?_⟩
      · intro entry mem
        rcases List.mem_cons.mp mem with x | x
        · subst entry; exact issued
        · exact agree entry x
      · intro extra
        rw [Nat.succ_add]
        simp only [drive,e,run,issued]
        rw [rest extra]
        rfl

/-- Inputs provided by the source static completeness proofs, not by
any provider or phase result: each logical source head exposes its actual
Go, and each theory source head has its own prior reserveAt receipt. -/
structure FrontSealed (R : Root) (k : Nat) (hk : 1 < k) : Prop where
  logical : ∀ {C F : Frame} (u : Handle R k F) (e : Env (Code R k) k C F),
    asRule u.source.cursor.proof = none →
    ∃ nextCmd, next hk (.exec (.authored u) e) = .act (.go nextCmd)
  theory : ∀ {C F : Frame} (u : Handle R k F) (e : Env (Code R k) k C F),
    (asRule u.source.cursor.proof).isSome = true →
    ∃ p : Leaf u, Leaf.prepare u = some p ∧ next hk (.exec (.authored u) e) =
      .pending ⟨F,F,u,p,.named F,e⟩

def booked {R : Root} {k : Nat} {C F : Frame} {u : Handle R k F}
    (p : Leaf u) (e : Env (Code R k) k C F) : Pending R k C := ⟨F,F,u,p,.named F,e⟩

def originalKey {R : Root} {k : Nat} {F : Frame} (u : Handle R k F) : MatKey R k := .leaf ⟨F,u⟩

theorem reachSnoc {R : Root} {k : Nat} {hk : 1 < k}
    {v : Valuation (MatReply (R:=R) (k:=k))} {n : Nat} {s t u : State R k}
    (h : Reached hk v n s t) (last : Edge hk v t u) : Reached hk v (n+1) s u := by
  induction h with
  | here => exact .step last (.here _)
  | step first _ ih => exact .step first (ih last)

theorem reachedSourceLogical {R : Root} {k : Nat} (hk : 1 < k) (front : FrontSealed R k hk)
    (v : Valuation (MatReply (R:=R) (k:=k))) {n : Nat} {C F : Frame} {s : State R k}
    (u : Handle R k F) (e : Env (Code R k) k C F) (turns : List Bool)
    (actual : Reached hk v n s ⟨C,.exec (.authored u) e,turns⟩)
    (logical : asRule u.source.cursor.proof = none) :
    ∃ c : Cmd (Code R k) k C, next hk (.exec (.authored u) e) = .act (.go c) ∧
      Reached hk v (n+1) s ⟨C,c,turns⟩ := by
  obtain ⟨c,hit⟩ := front.logical u e logical
  exact ⟨c,hit,reachSnoc actual (.action (.go c) hit rfl)⟩

theorem reachedTheoryObservation {R : Root} {k : Nat} (hk : 1 < k) (front : FrontSealed R k hk)
    (v : Valuation (MatReply (R:=R) (k:=k))) {n : Nat} {C F : Frame} {s : State R k}
    (u : Handle R k F) (e : Env (Code R k) k C F) (turns : List Bool)
    (actual : Reached hk v n s ⟨C,.exec (.authored u) e,turns⟩)
    {rule : Rule} (exactTag : asRule u.source.cursor.proof = some rule) :
    ∃ (p : Leaf u) (prior : List (Entry (MatReply (R:=R) (k:=k)))),
      p.request.rule = rule ∧ Leaf.prepare u = some p ∧ agrees v prior ∧
      ∀ fuel : Nat, run v (drive hk (n+(fuel+1)) s) =
        match v (originalKey u) with
        | none => ⟨prior,.pending (originalKey u)
            (fun b => drive hk fuel ⟨C,StockIndexedUnifiedFrontend23.resume (booked p e) b,turns⟩)⟩
        | some b =>
            let later := run v (drive hk fuel ⟨C,StockIndexedUnifiedFrontend23.resume (booked p e) b,turns⟩)
            ⟨prior ++ (⟨originalKey u,b⟩::later.support),later.out⟩ := by
  obtain ⟨p,prep,hit⟩ := front.theory u e (by simp [exactTag])
  have own : p.request.rule = rule := Option.some.inj (p.owned.sourceRule.symm.trans exactTag)
  obtain ⟨xs,agreed,later⟩ := runPastReached hk v actual
  refine ⟨p,xs,own,prep,agreed,?_⟩
  intro fuel
  rw [later (fuel+1)]
  have hit' : next hk (.exec (.authored u) e) = .pending (booked p e) := hit
  simp only [drive,hit',booked,originalKey,StockIndexedUnifiedFrontend23.Pending.key]
  cases issue : v (.leaf ⟨F,u⟩) <;> simp only [run,issue,push,List.append_nil]

abbrev HeadTotal (R : Root) (k : Nat) (hk : 1 < k) : Prop :=
  ∀ {C F D : Frame} (c : Cmd (Code R k) k C) (h : Handle R k F)
    (m : Mount k F D) (e : Env (Code R k) k C D), next hk c ≠ .uncompiled h m e

/-- Exhaustion, an observed but unselected fork, identity, and a returned
checked tree are kept as distinct constructors/actions. In particular,
completion of the observation script is not completion of a proof. -/
inductive Ended {R : Root} {k : Nat} (hk : 1 < k)
    (v : Valuation (MatReply (R:=R) (k:=k))) (fuel : Nat) (s : State R k) : Stop R k → Prop where
  | cutoff (t : State R k) : Reached hk v fuel s t → Ended hk v fuel s (.cutoff t)
  | visible (n : Nat) (t : State R k) (a : StockLazyUnifiedPlay.Action (Code R k) k t.ambient) :
      n < fuel → Reached hk v n s t → next hk t.cmd = .act a → follow a t.turns = none →
        Ended hk v fuel s (.output t a)

theorem prependEnded {R : Root} {k : Nat} {hk : 1 < k}
    {v : Valuation (MatReply (R:=R) (k:=k))} {fuel : Nat} {s t : State R k} {o : Stop R k}
    (edge : Edge hk v s t) (endAt : Ended hk v fuel t o) : Ended hk v (fuel+1) s o := by
  cases endAt with
  | cutoff seen reach => exact .cutoff seen (.step edge reach)
  | visible n seen a short reach output unselected =>
    exact .visible (n+1) seen a (Nat.succ_lt_succ short) (.step edge reach) output unselected

theorem driveStopSound {R : Root} {k : Nat} (hk : 1 < k) (total : HeadTotal R k hk)
    (v : Valuation (MatReply (R:=R) (k:=k))) (fuel : Nat) (s : State R k) {o : Stop R k}
    (finished : (run v (drive hk fuel s)).out = .complete o) : Ended hk v fuel s o := by
  induction fuel generalizing s with
  | zero =>
    simp only [drive,run] at finished
    cases finished
    exact .cutoff s (.here s)
  | succ fuel ih =>
    cases got : next hk s.cmd with
    | uncompiled h m e => exact False.elim (total s.cmd h m e got)
    | act a =>
      cases step : follow a s.turns with
      | none =>
        simp only [drive,got,step,run] at finished
        cases finished
        exact .visible 0 s a (Nat.zero_lt_succ _) (.here s) got step
      | some t =>
        simp only [drive,got,step] at finished
        exact prependEnded (.action a got step) (ih t finished)
    | pending p =>
      cases pub : v (.leaf (StockIndexedUnifiedFrontend23.Pending.key p)) with
      | none => simp [drive,got,run,pub] at finished
      | some b =>
        simp only [drive,got,run,pub,push] at finished
        exact prependEnded (.leaf p b got pub) (ih _ finished)
    | guard g m e =>
      cases pub : v (StockIndexedUnifiedBoundaries.guardKey g) with
      | none => simp [drive,got,run,pub] at finished
      | some b =>
        simp only [drive,got,run,pub,push] at finished
        exact prependEnded (.guard g m e b got pub) (ih _ finished)

#print axioms driveStopSound
#print axioms runPastReached
#print axioms reachedSourceLogical
#print axioms reachedTheoryObservation
end StockIndexedUnifiedPrefixBridge
