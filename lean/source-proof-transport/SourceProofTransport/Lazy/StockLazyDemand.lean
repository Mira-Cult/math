import SourceProofTransport.Lazy.StockLazyRun

set_option warningAsError true

namespace StockLazyRun
open Z3Source RichGentzen RichGentzen.Signed RichGentzen.Internal StockIndexedCutTree
open StockTheoryLeafEnvelope (Root nominal)
open StockLazyShellLocal

/-- Depth-limited controller for one branch, deliberately not a complete
proof of an And. The returned value contains the only requested leaf. -/
inductive Event where
  | reveal
  | localStep
  | select (right : Bool)
  | reserve (path : Site)
  deriving Repr, DecidableEq

inductive QuietWork where
  | reveal
  | localStep
  | select (right : Bool)

def QuietWork.event : QuietWork → Event
  | .reveal => .reveal
  | .localStep => .localStep
  | .select b => .select b

structure Reached (R : Root) (k : Nat) where
  C : Frame
  held : Demand R k C
  work : List QuietWork

def Reached.seen {R : Root} {k : Nat} (s : Reached R k) : List Event :=
  s.work.map QuietWork.event ++ [.reserve s.held.h.source.path]

def reservations (es : List Event) : List Site :=
  es.filterMap fun e => match e with | .reserve p => some p | _ => none

theorem noQuietReserve (xs : List QuietWork) : reservations (xs.map QuietWork.event) = [] := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [reservations,QuietWork.event] at * <;> exact ih

theorem Reached.one {R : Root} {k : Nat} (s : Reached R k) :
    reservations s.seen = [s.held.h.source.path] := by
  change reservations (s.work.map QuietWork.event ++ _) = _
  rw [show reservations (s.work.map QuietWork.event ++ [.reserve s.held.h.source.path]) =
      reservations (s.work.map QuietWork.event) ++ [s.held.h.source.path]
      by simp [reservations]]
  rw [noQuietReserve]
  rfl

def trackWith {R : Root} {k : Nat} (step : ∀ {C}, Cmd R k C → Action R k C) (right : Bool) :
    Nat → (Σ C : Frame, Cmd R k C) → Option (Reached R k)
  | 0,_ => none
  | fuel+1,⟨C,j⟩ => do
      let recGo := fun {D : Frame} (u : Cmd R k D) (e : QuietWork) => do
        let t ← trackWith step right fuel ⟨D,u⟩
        return {t with work:=e::t.work}
      match step j with
      | .reveal u => recGo u .reveal
      | .go u => recGo u .localStep
      | .andF _ _ _ _ _ L K => if right then recGo K (.select true) else recGo L (.select false)
      | .request d => some ⟨C,d,[]⟩
      | .identity .. | .outside _ => none

def track {R : Root} {k : Nat} (hk : 1 < k) (right : Bool) :
    Nat → (Σ C : Frame, Cmd R k C) → Option (Reached R k) := trackWith (next hk) right

abbrev NatPending {R : Root} {k : Nat} {C : Frame} (d : Demand R k C) :=
  StockDeferredReadyAll.PendingNat d.leaf.seal d.frame

def natPending {R : Root} {k : Nat} {C : Frame} (d : Demand R k C) : Option (NatPending d) := do
  let request := d.leaf.request
  match rule : request.rule with
  | .eqRefl .nat (.num term) =>
    if height : 1 < request.context.length then
      if wf : term.wf request.context = true then
        if sorted : well request.context.length request.target = true then
          let row := fun i : Nat => pos (.number (nominal request.scope .nat i))
          if checks : (StockScopedNumber.uses term).all
              (fun i => decide (request.target[i]? = some (row i))) = true then
            let x := RichGentzen.num (nominal request.scope) term
            match atResult : StockTheoryRelationAdapters.physical request (.right 0)
                (neg (.equality .nat x x)) with
            | none => none
            | some i =>
              some ⟨d.leaf.exactRoof,term,rule,height,wf,sorted,
                (fun j inUses => of_decide_eq_true ((List.all_eq_true.mp checks) j inUses)),
                ⟨i,atResult⟩⟩
          else none
        else none
      else none
    else none
  | _ => none

structure InstalledNat {R : Root} {k : Nat} {C : Frame} (d : Demand R k C) where
  result : StockDeferredReadyAll.Installed d.leaf.seal d.frame

def finishNat {R : Root} {k : Nat} {C : Frame} {d : Demand R k C}
    (p : NatPending d) : InstalledNat d := ⟨d.leaf.serveNat p⟩

theorem InstalledNat.audit {R : Root} {k : Nat} {C : Frame} {d : Demand R k C}
    (v : InstalledNat d) :
    v.result.reply.proof.audit k (bracket d.frame) = true := by
  let p := v.result.reply.proof
  change p.audit k (bracket d.frame) = true
  have h := congrArg (fun n => p.audit n d.leaf.request.target = true) d.leaf.exactHeight
  have h' := congrArg (fun B => p.audit k B = true) d.leaf.exactRoof.symm
  exact Eq.mp h' (Eq.mp h v.result.checked)

structure Completed (R : Root) (k : Nat) where
  atPort : Reached R k
  install : InstalledNat atPort.held

/-- The single binding of p is the only served proof. No computation
reads the unselected demand's entry, source reservation, or provider. -/
def finishReached {R : Root} {k : Nat} (t : Reached R k) : Option (Completed R k) := do
  let p ← natPending t.held
  pure ⟨t,finishNat p⟩

theorem selectedRequest {R : Root} {p : Site} {s : StockTheoryLeafEnvelope.Sealed R p}
    {K : StockTheoryLeafEnvelope.Kit} {r : StockTheoryLeafEnvelope.Reply}
    (h : StockTheoryLeafEnvelope.construct s K = some r) : r.request = s.request := by
  unfold StockTheoryLeafEnvelope.construct at h
  cases eq : K s.request with
  | none => simp [eq] at h
  | some b =>
    by_cases good : StockTheoryLeafEnvelope.accept s b = true
    · have be : b = r := by simpa [eq,good] using h
      subst r
      exact of_decide_eq_true ((Bool.and_eq_true_iff.mp good).1)
    · simp [eq,good] at h

def Value.negSlot {R : Root} {k : Nat} {C : Frame} {s : Signed} :
    Value R k C s → Option Nat
  | .negative q => some q.owner.2.slot
  | _ => none

def Env.firstNegSlot {R : Root} {k : Nat} {C F : Frame} :
    Env R k C F → Option Nat
  | .nil => none
  | .cons v _ => v.negSlot

def Demand.firstNegSlot {R : Root} {k : Nat} {C : Frame} (d : Demand R k C) : Option Nat :=
  d.env.firstNegSlot

structure ReadyNat (R : Root) (k : Nat) where
  port : Reached R k
  checked : NatPending port.held

def ReadyNat.finish {R : Root} {k : Nat} (s : ReadyNat R k) : Completed R k :=
  ⟨s.port,finishNat s.checked⟩

def Reached.prepareNat {R : Root} {k : Nat} (s : Reached R k) : Option (ReadyNat R k) :=
  (natPending s.held).map (fun n => ⟨s,n⟩)

theorem Completed.receipt {R : Root} {k : Nat} (t : Completed R k) :
    t.install.result.reply.request = t.atPort.held.leaf.request :=
  selectedRequest t.install.result.selected

namespace Smoke
open StockLazyShellLocal.Smoke

def both (right : Bool) : Option (Reached andRoot 2) :=
  track (by decide) right 6 ⟨_,start andH⟩

def leftSeen : List Event :=
  [.reveal,.localStep,.select false,.localStep,.localStep,.reserve [0]]

def rightSeen : List Event :=
  [.reveal,.localStep,.select true,.localStep,.localStep,.reserve [1]]

def leftReady : Option (ReadyNat andRoot 2) :=
  (both false).bind Reached.prepareNat

def leftDigest : Option (List Event × Option Nat × Site) :=
  leftReady.map fun s =>
    (s.port.seen,s.port.held.firstNegSlot,s.port.held.leaf.request.sourcePath)

/-- Read off exact selected operand slot and source path without expanding
the selected provider's output. -/
theorem leftExact : leftDigest = some (leftSeen,some 0,[0]) := by decide
example : (both true).map Reached.seen = some rightSeen := by decide

def installLeft : Option (Completed andRoot 2) :=
  leftReady.map ReadyNat.finish

theorem installLeft_isSome : installLeft.isSome = true := by
  cases e : leftReady with
  | none =>
    have bad := leftExact
    simp [leftDigest,e] at bad
  | some s => simp [installLeft,e]

theorem exact_left_audit {r : Completed andRoot 2} (_h : installLeft = some r) :
    r.install.result.reply.proof.audit 2 (bracket r.atPort.held.frame) = true :=
  r.install.audit

theorem exact_left_origin {r : Completed andRoot 2} (h : installLeft = some r) :
    r.install.result.reply.request.sourcePath = [0] := by
  rw [r.receipt]
  cases eq : leftReady with
  | none => simp [installLeft,eq] at h
  | some t =>
    have et : t.finish = r := by simpa [installLeft,eq] using h
    have l := leftExact
    simp only [leftDigest,eq,Option.map_some,Option.some.injEq,Prod.mk.injEq] at l
    rw [← et]
    exact l.2.2

end Smoke
end StockLazyRun
