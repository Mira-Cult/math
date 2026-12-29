import SourceProofTransport.Lazy.StockLazyDemand

set_option warningAsError true

namespace StockLazyWeakId
open Z3Source RichGentzen RichGentzen.Signed RichGentzen.Internal StockIndexedCutTree
open StockTheoryLeafEnvelope (Root Cursor nominal moveWith)
open StockLazyShellLocal
open StockLazyRun (Cmd Action Env)

inductive Side where | left | right

def Side.apply (s : Side) (a : Fm) (p : Pf) : Pf :=
  match s with
  | .left => .wkL a p
  | .right => .wkR a p

def Side.aperture (s : Side) (a : Fm) (q : Seq) : Seq :=
  match s with
  | .left => ⟨a::q.ant,q.suc⟩
  | .right => ⟨q.ant,a::q.suc⟩

structure WeakInput (c : Ctx) (s : Side) (a : Fm) (p : Pf) (q : Seq) where
  child : Seq
  checked : infer c p = some child
  conclusion : q = s.aperture a child

def weakInput {c : Ctx} {s : Side} {a : Fm} {p : Pf} {q : Seq}
    (ok : infer c (s.apply a p) = some q) : WeakInput c s a p q := by
  cases e : infer c p with
  | none => cases s <;> simp [Side.apply,infer,e] at ok
  | some x =>
    have target : q = s.aperture a x := by
      cases s <;> (simp only [Side.apply,infer,e,OpenWf.needed,Option.some.injEq] at ok
                   exact ok.2.symm)
    exact ⟨x,e,target⟩

def Side.split (s : Side) (u : Cursor) (a : Fm) (q : Seq) : Br × Signed × Br :=
  let A := form (nominal u.binders) a
  let G := sideG u
  let X := sideL u q.ant
  let Y := sideR u q.suc
  match s with
  | .left => (G,pos A,X++Y)
  | .right => (G++X,neg A,Y)

theorem Side.shift (s : Side) (u : Cursor) (a : Fm) (q : Seq) :
    let (p,m,d) := s.split u a q
    StockNominalShells.bracket (nominal u.binders) u.ctx (s.aperture a q) = p++m::d := by
  cases s <;> first | rfl | simp [Side.split,Side.aperture,StockNominalShells.bracket,sideG,sideL,sideR,List.append_assoc]

theorem Side.eraseRow (s : Side) (u : Cursor) (a : Fm) (q : Seq) :
    let (p,_,d) := s.split u a q
    StockNominalShells.bracket (nominal u.binders) u.ctx q = p++d := by
  cases s <;> simp only [Side.split,StockNominalShells.bracket,sideG,sideL,sideR,List.append_assoc]

def weakView {R : Root} {k : Nat} {F : Frame} (h : Handle R k F) (s : Side)
    (a : Fm) (p : Pf) (tag : h.source.cursor.proof = s.apply a p) : View R k F := by
  let I := weakInput (tag ▸ h.source.checked)
  let z := s.split h.source.cursor a I.child
  have frame : bracket F = z.1 ++ z.2.1 :: z.2.2 :=
    h.frame.trans ((congrArg (StockNominalShells.bracket
      (nominal h.source.cursor.binders) h.source.cursor.ctx) I.conclusion).trans
      (s.shift h.source.cursor a I.child))
  obtain ⟨P,M,j,pEq,mEq⟩ := splitFrame _ _ frame
  cases M with
  | nil => simp [bracket] at mEq
  | cons x D =>
    simp only [StockIndexedCutTree.ITree.bracket_cons,List.cons.injEq] at mEq
    let pmap : ThinMap F (P++D) := Eq.mpr
      (congrArg (fun Q => ThinMap Q (P++D)) j) (Thin.drop x P D)
    let child := childCursor h.source.cursor 0 [] p
    have edge : moveWith (fun _ => some h.source.header) h.source.cursor 0 = some child := by
      cases s <;> (simp only [moveWith,tag,Side.apply]; rfl)
    have exactFrame : bracket (P++D) = hdr (h.source.kid 0 child edge I.child I.checked) := by
      change bracket (P++D) = StockNominalShells.bracket (nominal h.source.cursor.binders) h.source.cursor.ctx I.child
      exact (bracketApp P D).trans ((congrArg (fun x => x ++ bracket D) pEq).trans
        ((congrArg (fun x => z.1 ++ x) mEq.2).trans (s.eraseRow h.source.cursor a I.child).symm))
    exact ⟨_,h.child 0 child edge I.child I.checked h.height exactFrame (wellPull pmap h.sorted),pmap⟩

def exactRead {F : Frame} {m : Signed} {i : Nat}
    (hit : (bracket F)[i]? = some m) : (r : Role) × Read F r m := by
  cases e : F[i]? with
  | none => simp [bracket,List.getElem?_map,e] at hit
  | some x =>
    have hs : x.sign = m := by simpa [bracket,List.getElem?_map,e] using hit
    rcases x with ⟨r,s⟩
    cases hs
    exact ⟨r,⟨i,e⟩⟩

/-- Direct neutral identity interaction on the original two authored ports.
This is the new source-level Id microcontract, not a claim that legacy
compiled compound identity has this exact number of eager target steps. -/
def idPlay {R : Root} {k : Nat} {C F : Frame} (h : Handle R k F)
    (g : Env R k C F) (a : Fm) (tag : h.source.cursor.proof = .id a) : Cmd R k C := by
  have eq : h.source.header = ⟨[a],[a]⟩ := by
    have chk : infer h.source.cursor.ctx (.id a) = some h.source.header := tag ▸ h.source.checked
    simp only [infer,OpenWf.needed,Option.some.injEq] at chk
    exact chk.2.symm
  let G := sideG h.source.cursor
  let A := form (nominal h.source.cursor.binders) a
  have exactF : bracket F = G++[pos A,neg A] := by
    rw [h.frame]
    unfold hdr
    rw [eq]
    simp [StockNominalShells.bracket,G,sideG,A]
  have posHit : (bracket F)[G.length]? = some (pos A) := by rw [exactF]; simp
  have negHit : (bracket F)[G.length+1]? = some (neg A) := by
    rw [exactF,List.getElem?_append_right (by omega)]
    simp
  exact .play (g.read (exactRead posHit).2) (StockLazyRun.negativeAt (g.read (exactRead negHit).2))

def next {R : Root} {k : Nat} {C : Frame} (hk : 1 < k) : Cmd R k C → Action R k C
  | .source h g =>
    match e : h.source.cursor.proof with
    | .wkL a p => .reveal (.pull (weakView h .left a p e) g)
    | .wkR a p => .reveal (.pull (weakView h .right a p e) g)
    | .id a => .go (idPlay h g a e)
    | _ => StockLazyRun.next hk (.source h g)
  | j => StockLazyRun.next hk j

end StockLazyWeakId
namespace StockLazyWeakId.Smoke
open Z3Source StockIndexedCutTree
open StockTheoryLeafEnvelope (Root)
open StockLazyShellLocal StockLazyShellLocal.Smoke
open StockLazyRun

def L : Pf := .wkR a p
def ignoreRoot : Root := ⟨C,.cut a L (.wkL a p)⟩
def forceRoot : Root := ⟨C,.cut a L (.id a)⟩
def goal : Seq := ⟨[],[a]⟩

theorem sameRootGoal :
    infer C ignoreRoot.original = some goal ∧ infer C forceRoot.original = some goal :=
  ⟨rfl,rfl⟩

def ignoreH : Handle ignoreRoot 2 [⟨andRole,RichGentzen.Signed.neg ea⟩] :=
  rootHandle ignoreRoot goal rfl (by decide)

def forceH : Handle forceRoot 2 [⟨andRole,RichGentzen.Signed.neg ea⟩] :=
  rootHandle forceRoot goal rfl (by decide)

def ignorePath : Option (Reached ignoreRoot 2) :=
  trackWith (StockLazyWeakId.next (by decide)) false 6 ⟨_,start ignoreH⟩
def forcePath : Option (Reached forceRoot 2) :=
  trackWith (StockLazyWeakId.next (by decide)) false 9 ⟨_,start forceH⟩

inductive Trial (R : Root) (k : Nat) where
  | refused : Reached R k → Trial R k
  | funded : ReadyNat R k → Trial R k

def atDemand {R : Root} {k : Nat} (sentinel : Option Site) (s : Reached R k) : Option (Trial R k) :=
  if sentinel = some s.held.h.source.path then some (.refused s)
  else s.prepareNat.map .funded

def Trial.commit {R : Root} {k : Nat} : Trial R k → Option (Completed R k)
  | .refused _ => none
  | .funded s => some s.finish

def Trial.receipt {R : Root} {k : Nat} : Trial R k → List Site × List Site
  | .refused s => (reservations s.seen,[])
  | .funded s => (reservations s.port.seen,[s.port.held.h.source.path])

def ignoreBlocked : Option (Trial ignoreRoot 2) :=
  ignorePath.bind (atDemand (some [0,0]))
def forceBlocked : Option (Trial forceRoot 2) :=
  forcePath.bind (atDemand (some [0,0]))
def forceRestored : Option (Trial forceRoot 2) :=
  forcePath.bind (atDemand none)

/-- (Requested sites, source-local one-install tariff upon commit). -/
theorem ignore_exact : ignoreBlocked.map Trial.receipt = some ([[1,0]],[[1,0]]) := by decide
theorem force_exact : forceBlocked.map Trial.receipt = some ([[0,0]],[]) := by decide
theorem restore_exact : forceRestored.map Trial.receipt = some ([[0,0]],[[0,0]]) := by decide

theorem commits {R : Root} {k : Nat} {t : Trial R k} {d : Completed R k}
    (_eq : t.commit = some d) :
    d.install.result.reply.proof.audit k (bracket d.atPort.held.frame) = true :=
  d.install.audit

theorem ignoreSucceeds : (ignoreBlocked.bind Trial.commit).isSome = true := by
  cases h : ignoreBlocked with
  | none =>
    have e := ignore_exact
    simp [h] at e
  | some r =>
    cases r with
    | refused =>
      have e := ignore_exact
      simp [h,Trial.receipt] at e
    | funded => simp [Trial.commit]

theorem forceRefuses : (forceBlocked.bind Trial.commit).isSome = false := by
  cases h : forceBlocked with
  | none => simp
  | some r =>
    cases r with
    | refused => simp [Trial.commit]
    | funded =>
      have e := force_exact
      simp [h,Trial.receipt] at e

theorem restoreSucceeds : (forceRestored.bind Trial.commit).isSome = true := by
  cases h : forceRestored with
  | none =>
    have e := restore_exact
    simp [h] at e
  | some r =>
    cases r with
    | refused =>
      have e := restore_exact
      simp [h,Trial.receipt] at e
    | funded => simp [Trial.commit]

theorem debitAgrees {R : Root} {k : Nat} (r : Trial R k) :
    r.receipt.2.length = if r.commit.isSome then 1 else 0 := by cases r <;> rfl

end StockLazyWeakId.Smoke
