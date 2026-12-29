import SourceProofTransport.Lazy.StockLazyRouteFork

set_option warningAsError true

namespace StockLazyDualFork
open Z3Source RichGentzen RichGentzen.Signed RichGentzen.Internal StockIndexedCutTree
open StockTheoryLeafEnvelope (Root)
open StockLazyShellLocal StockLazyLogicalPlan
open StockCanonicalArc (Op Hop)
open StockLazyRouteEnv (Grow Running localRole)
open StockLazyRouteFork (Arm Branch principalRead_slot)

def pairE (a b : E) := E.conj a b
def lexicalRow (site : Site) (F : Frame) (a b : E) : Row :=
  ⟨localRole site 0 F,neg (pairE a b)⟩
def ambientRow (C : Frame) (owner : Role) (a b : E) : Row :=
  ⟨StockReadyAll.newRole C owner 0,neg (pairE a b)⟩

structure Intro (R : Root) (k : Nat) (F : Frame) (site : Site) (a b : E) where
  slot : Option Nat
  paid : PaidHop k site 0 F (⟨.notT (pairE a b),slot⟩ : Hop)
  tail : StockLazyLogicalExec.State R k site 1 (lexicalRow site F a b::F)

def Intro.split {R : Root} {k : Nat} {F : Frame} {site : Site} {a b : E}
    (s : StockLazyLogicalExec.State R k site 0 F) : Option (Intro R k F site a b) := by
  cases StockLazyLogicalExec.step s with
  | atBody _ => exact none
  | @advance h p tail =>
    rcases h with ⟨op,i⟩
    if eq : op = .notT (pairE a b) then
      subst op
      exact some ⟨i,p,tail⟩
    else exact none

def Intro.reader {R : Root} {k : Nat} {F : Frame} {site : Site} {a b : E}
    (p : Intro R k F site a b) : (r : Role) × Read F r (pos (.neg (pairE a b))) :=
  StockLazyRouteEnv.principalRead p.paid.focus rfl

theorem Intro.readerSlot {R : Root} {k : Nat} {F : Frame} {site : Site} {a b : E}
    (p : Intro R k F site a b) : p.slot = some p.reader.2.slot :=
  principalRead_slot p.paid.focus rfl

theorem orderedReader {F : Frame} {s : Signed}
    {p q : (r : Role) × Read F r s} (same : p.2.slot = q.2.slot) : p = q := by
  rcases p with ⟨r,⟨i,hi⟩⟩
  rcases q with ⟨t,⟨j,hj⟩⟩
  change i = j at same
  subst j
  have e : r = t := congrArg Row.role (Option.some.inj (hi.symm.trans hj))
  subst t
  rfl

theorem Intro.sameReader {R : Root} {k : Nat} {F : Frame} {site : Site} {a b : E}
    {p q : Intro R k F site a b} (same : p.slot = q.slot) :
    p.reader = q.reader :=
  orderedReader (Option.some.inj (p.readerSlot.symm.trans (same.trans q.readerSlot)))

structure Plan (R : Root) (k : Nat) (C F : Frame) (site : Site) (a b : E) where
  first : Intro R k F site a b
  second : Intro R k F site a b
  same : first.slot = second.slot
  L : Arm R k (lexicalRow site F a b::F) site 1 a b false
  Q : Arm R k (lexicalRow site F a b::F) site 1 a b true
  leftRead : L.index = some 0
  rightRead : Q.index = some 0
  capture : StockReadyAll.Env k C F
  port : Role
  actual : Read C port (pos (.neg (pairE a b)))
  fromRead : capture.read first.reader.2 = .neutral actual

/-- Both original routes must use the same physical NotT port and the
same freshly held lexical row at their AndF. Source/site attachment is
supplied by checked SealedHead, not by equality of printed formulas. -/
def fromHead {R : Root} {k : Nat} {C F : Frame} {u : Handle R k F} {a b : E}
    (h : SealedHead R k F u) (g : StockReadyAll.Env k C F) :
    Option (Plan R k C F u.source.path a b) := do
  let ⟨_,l⟩ ← h.suspended.choose 0
  let ⟨_,r⟩ ← h.suspended.choose 1
  let uL ← Intro.split (a:=a) (b:=b) (StockLazyLogicalExec.state l)
  let uR ← Intro.split (a:=a) (b:=b) (StockLazyLogicalExec.state r)
  if same : uL.slot = uR.slot then
    let L ← Arm.ofRoute false uL.tail
    let Q ← Arm.ofRoute true uR.tail
    if both : L.index = some 0 ∧ Q.index = some 0 then
      match actual : g.read uL.reader.2 with
      | .neutral p => some ⟨uL,uR,same,L,Q,both.1,both.2,g,_,p,actual⟩
      | _ => none
    else none
  else none

def Plan.lexicalCapture {R : Root} {k : Nat} {C F : Frame} {site : Site} {a b : E}
    (p : Plan R k C F site a b) :
    StockReadyAll.Env k C (lexicalRow site F a b::F) :=
  .cons (.negOut (p.capture.read p.first.reader.2)) p.capture

def Plan.openedCapture {R : Root} {k : Nat} {C F : Frame} {site : Site} {a b : E}
    (p : Plan R k C F site a b) :
    StockReadyAll.Env k (ambientRow C p.port a b::C) (lexicalRow site F a b::F) :=
  p.lexicalCapture.lift (ambientRow C p.port a b)

theorem Plan.openedRetainsNegOut {R : Root} {k : Nat} {C F : Frame} {site : Site} {a b : E}
    (p : Plan R k C F site a b) :
    (p.openedCapture.read (r := (lexicalRow site F a b).role) (m := neg (pairE a b)) ⟨0,rfl⟩) =
      .negOut (.neutral (StockReadyMath.liftRead p.actual (ambientRow C p.port a b))) := by
  change StockReadyAll.Value.negOut ((p.capture.read p.first.reader.2).lift _) = _
  rw [p.fromRead]
  rfl

theorem Plan.oldIsNotNew {R : Root} {k : Nat} {C F : Frame} {site : Site} {a b : E}
    (p : Plan R k C F site a b) :
    (p.openedCapture.read (r := (lexicalRow site F a b).role) (m := neg (pairE a b)) ⟨0,rfl⟩) ≠
      .neutral (r := (ambientRow C p.port a b).role) ⟨0,rfl⟩ := by
  rw [p.openedRetainsNegOut]
  intro e
  cases e

def Plan.branch {R : Root} {k : Nat} {C F : Frame} {site : Site} {a b : E}
    (p : Plan R k C F site a b) : Bool → Branch R k site 1
  | false =>
    let z := ambientRow C p.port a b
    let row : Row := ⟨StockReadyAll.newRole (z::C) z.role 0,neg a⟩
    ⟨row::z::C,_,⟨p.L.tail,.cons (.castN (.nil a) (.neutral ⟨0,rfl⟩)) (p.openedCapture.lift row)⟩⟩
  | true =>
    let z := ambientRow C p.port a b
    let row : Row := ⟨StockReadyAll.newRole (z::C) z.role 1,neg b⟩
    ⟨row::z::C,_,⟨p.Q.tail,.cons (.castN (.nil b) (.neutral ⟨0,rfl⟩)) (p.openedCapture.lift row)⟩⟩

def Plan.proofJobs {R : Root} {k : Nat} {C F : Frame} {site : Site} {a b : E}
    (p : Plan R k C F site a b) :
    Branch R k site 1 × Branch R k site 1 := (p.branch false,p.branch true)

/-- No actual bad-mode child may be claimed from this neutral-opening
contour: the original positive ancestor is still a live ambient read. -/
theorem Plan.noBadHere {R : Root} {k : Nat} {C F : Frame} {site : Site} {a b : E}
    (p : Plan R k C F site a b) : StockArithmeticTerminal.badRoof (bracket C) ≠ true :=
  fun h => StockArithmeticTerminal.badPositive h _ p.actual.mem

theorem Plan.noBadOpened {R : Root} {k : Nat} {C F : Frame} {site : Site} {a b : E}
    (p : Plan R k C F site a b) :
    StockArithmeticTerminal.badRoof (bracket (ambientRow C p.port a b :: C)) ≠ true :=
  fun h => StockArithmeticTerminal.badPositive h _
    (StockReadyMath.liftRead p.actual (ambientRow C p.port a b)).mem

/-- Original local equation: applying the real pair to the old lexical
negOut resumes the actual source producer, before exposing ambient NotT. -/
theorem pair_negOut {k : Nat} {C : Frame} {a b : E} {r : Role}
    (h : Read C r (pos (.neg (pairE a b))))
    (u : StockReadyAll.Value k C (pos a)) (v : StockReadyAll.Value k C (pos b)) :
    StockReadyAll.step (.play (.pair u v) (.negOut (.neutral h)) (.nil (pairE a b))) =
      .go (.play (.neutral h) (.affirm (.castP (.nil (pairE a b)) (.pair u v)))
        (.nil (E.neg (pairE a b)))) := rfl

theorem open_ambient {k : Nat} {C : Frame} {a b : E} {r : Role}
    (h : Read C r (pos (.neg (pairE a b))))
    (u : StockReadyAll.Value k C (pos a)) (v : StockReadyAll.Value k C (pos b)) :
    let row := ambientRow C r a b
    StockReadyAll.step (.play (.neutral h) (.affirm (.castP (.nil (pairE a b)) (.pair u v)))
        (.nil (E.neg (pairE a b)))) =
      .notT (pairE a b) row.role h
        (.play ((.castP (.nil (pairE a b)) (.pair u v) : StockReadyAll.Value k C _).lift row)
          (.neutral ⟨0,rfl⟩) (.nil (pairE a b))) := rfl

theorem open_pair {k : Nat} {C : Frame} {a b : E} {r : Role}
    (u : StockReadyAll.Value k C (pos a)) (v : StockReadyAll.Value k C (pos b)) :
    let row := ambientRow C r a b
    StockReadyAll.step
      (.play ((.castP (.nil (pairE a b)) (.pair u v) : StockReadyAll.Value k C _).lift row)
        (.neutral ⟨0,rfl⟩) (.nil (pairE a b))) =
    StockReadyAll.step
      (.play (.pair (u.lift row) (v.lift row)) (.neutral ⟨0,rfl⟩) (.nil (pairE a b))) := rfl

theorem invoke_saved {k : Nat} {C F : Frame} {a : E} {r t : Role}
    (G : StockReadyAll.Env k C F) (h : Read C r (neg a))
    (P : StockReadyAll.SourceTree k (⟨t,neg a⟩::F)) :
    StockReadyAll.step (.play (.suspend P G) (.neutral h) (.nil a)) =
      .go (.exec P (.cons (.castN (.nil a) (.neutral h)) G)) := rfl


theorem Plan.exec_intro {R : Root} {k : Nat} {C F : Frame} {site : Site} {a b : E}
    (p : Plan R k C F site a b)
    (K : StockReadyAll.SourceTree k (lexicalRow site F a b::F)) :
    StockReadyAll.step (.exec (.notT (pairE a b) _ p.first.reader.2 K) p.capture) =
      .go (.exec K p.lexicalCapture) := rfl

theorem Plan.exec_pair {R : Root} {k : Nat} {C F : Frame} {site : Site} {a b : E}
    (p : Plan R k C F site a b) {l r : Role}
    (L : StockReadyAll.SourceTree k (⟨l,neg a⟩::lexicalRow site F a b::F))
    (Q : StockReadyAll.SourceTree k (⟨r,neg b⟩::lexicalRow site F a b::F)) :
    StockReadyAll.step (.exec
      (.andF a b l r (r := (lexicalRow site F a b).role) ⟨0,rfl⟩ L Q) p.lexicalCapture) =
       .go (.play (.pair (.suspend L p.lexicalCapture) (.suspend Q p.lexicalCapture))
         (.negOut (.neutral p.actual)) (.nil (pairE a b))) := by
  change StockReadyAll.Action.go
    (.play (.pair (.suspend L p.lexicalCapture) (.suspend Q p.lexicalCapture))
      (.negOut (p.capture.read p.first.reader.2)) (.nil (pairE a b))) = _
  rw [p.fromRead]


def Plan.leftCodeFrame {R : Root} {k : Nat} {C F : Frame} {site : Site} {a b : E}
    (p : Plan R k C F site a b) : Frame :=
  Grow site 1 (lexicalRow site F a b::F) (⟨.andF1 a b,p.L.index⟩ : Hop)

def Plan.rightCodeFrame {R : Root} {k : Nat} {C F : Frame} {site : Site} {a b : E}
    (p : Plan R k C F site a b) : Frame :=
  Grow site 1 (lexicalRow site F a b::F) (⟨.andF2 a b,p.Q.index⟩ : Hop)

theorem Plan.actualSelectedLeft {R : Root} {k : Nat} {C F : Frame} {site : Site} {a b : E}
    (p : Plan R k C F site a b) (S : StockReadyAll.SourceTree k p.leftCodeFrame) :
    let z := ambientRow C p.port a b
    let x : Row := ⟨StockReadyAll.newRole (z::C) z.role 0,neg a⟩
    StockReadyAll.step
      (.play ((.suspend S p.openedCapture : StockReadyAll.Value k (z::C) (pos a)).lift x)
        (.neutral ⟨0,rfl⟩) (.nil a)) =
     .go (.exec S (p.branch false).2.2.env) := rfl

theorem Plan.actualSelectedRight {R : Root} {k : Nat} {C F : Frame} {site : Site} {a b : E}
    (p : Plan R k C F site a b) (S : StockReadyAll.SourceTree k p.rightCodeFrame) :
    let z := ambientRow C p.port a b
    let x : Row := ⟨StockReadyAll.newRole (z::C) z.role 1,neg b⟩
    StockReadyAll.step
      (.play ((.suspend S p.openedCapture : StockReadyAll.Value k (z::C) (pos b)).lift x)
        (.neutral ⟨0,rfl⟩) (.nil b)) =
     .go (.exec S (p.branch true).2.2.env) := rfl

namespace Smoke
open StockLazyLogicalPlan.Smoke
def term : E := form (StockTheoryLeafEnvelope.nominal []) A
def foil : Row := ⟨⟨[99],[]⟩,pos (.neg (pairE term (.neg term)))⟩
def fixture := (prepare impLH).bind fun h =>
  fromHead (a:=term) (b:=.neg term) h ((StockReadyAll.Env.seed _).lift foil)
def outline : Option (Site × Site × Nat × Nat) := fixture.map fun p =>
  (p.L.tail.body.h.source.path,p.Q.tail.body.h.source.path,p.first.reader.2.slot,p.actual.slot)

set_option maxHeartbeats 1200000 in
theorem originalNotFoil : outline = some ([0],[1],2,3) := by decide

end Smoke

theorem deny_negOut {k : Nat} {C : Frame} {a b : E}
    (h : StockReadyAll.Value k C (neg (pairE a b)))
    (u : StockReadyAll.Value k C (pos a)) (v : StockReadyAll.Value k C (pos b)) :
    StockReadyAll.step (.play (.pair u v) (.negOut (.deny h)) (.nil (pairE a b))) =
      .go (.play (.deny h) (.affirm (.castP (.nil (pairE a b)) (.pair u v)))
        (.nil (E.neg (pairE a b)))) := rfl

theorem deny_returns {k : Nat} {C : Frame} {a b : E}
    (h : StockReadyAll.Value k C (neg (pairE a b)))
    (u : StockReadyAll.Value k C (pos a)) (v : StockReadyAll.Value k C (pos b)) :
    StockReadyAll.step
      (.play (.deny h) (.affirm (.castP (.nil (pairE a b)) (.pair u v)))
        (.nil (E.neg (pairE a b)))) =
      .go (.play (.castP (.nil (pairE a b)) (.pair u v)) h (.nil (pairE a b))) := rfl

theorem explicitDenyCreated {k : Nat} {C : Frame} {a : E} {r : Role}
    (h : Read C r (neg a)) (old : StockReadyAll.Value k C (neg (.neg a))) :
    StockReadyAll.step (.play (.posOut old) (.neutral h) (.nil a)) =
      .go (.play (.deny (.castN (.nil a) (.neutral h))) old (.nil (E.neg a))) := rfl

open StockArithmeticTerminal (badRoof bad badNegative badCons)

theorem genuineImpBadBranch {C : Frame} {r : Role} {a b : E}
    (hit : Read C r (neg (pairE a (.neg b)))) (old : badRoof (bracket C) = true) :
    bad a = true ∧ bad b.neg = false ∧
      badRoof (bracket (⟨StockReadyAll.newRole C r 0,neg a⟩::C)) = true := by
  have whole := badNegative old hit.mem
  have left : bad a = true := by
    simpa [pairE,bad] using whole
  exact ⟨left,rfl,badCons old left⟩

theorem noOrBadNeutral {C : Frame} {r : Role} {a b : E}
    (hit : Read C r (neg (pairE (.neg a) (.neg b)))) :
    badRoof (bracket C) ≠ true := by
  intro old
  have whole := badNegative old hit.mem
  simp [pairE,bad] at whole

#print axioms fromHead
#print axioms Plan.oldIsNotNew
#print axioms open_pair
end StockLazyDualFork
