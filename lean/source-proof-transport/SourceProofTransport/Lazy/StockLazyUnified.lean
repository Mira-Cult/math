import SourceProofTransport.Lazy.StockLazyTerminal
import SourceProofTransport.Lazy.StockLazyDualFork
import SourceProofTransport.Lazy.StockLazyExLCompile

set_option warningAsError true

namespace StockLazyUnified
open Z3Source RichGentzen RichGentzen.Signed RichGentzen.Internal StockIndexedCutTree
open StockTheoryLeafEnvelope (Root nominal)
open StockLazyShellLocal StockLazyLogicalPlan

inductive Head where
  | id | botL | cut | wkL | wkR | ctrL | ctrR | unfocusL | unfocusR
  | negL | negR | andL1 | andL2 | andR | orL | orR1 | orR2 | impL | impR
  | allL | allR | exL | exR
  deriving DecidableEq, Repr

def classify : Pf → Option Head
  | .id .. => some .id
  | .botL => some .botL
  | .cut .. => some .cut
  | .wkL .. => some .wkL
  | .wkR .. => some .wkR
  | .ctrL .. => some .ctrL
  | .ctrR .. => some .ctrR
  | .unfocusL .. => some .unfocusL
  | .unfocusR .. => some .unfocusR
  | .negL .. => some .negL
  | .negR .. => some .negR
  | .andL1 .. => some .andL1
  | .andL2 .. => some .andL2
  | .andR .. => some .andR
  | .orL .. => some .orL
  | .orR1 .. => some .orR1
  | .orR2 .. => some .orR2
  | .impL .. => some .impL
  | .impR .. => some .impR
  | .allL .. => some .allL
  | .allR .. => some .allR
  | .exL .. => some .exL
  | .exR .. => some .exR
  | _ => none

inductive Why where
  | badPlan | ambientCut | missingFamily | notDirectFork | nonNeutralOpening | nonPairedCapture | materialHeader
  deriving DecidableEq, Repr

inductive Cmd (R : Root) (k : Nat) (C : Frame) where
  | source {F : Frame} : Handle R k F → StockReadyAll.Env k C F → Cmd R k C
  | prior : StockLazyRun.Cmd R k C → Cmd R k C
  | route {F : Frame} {site : Site} {tag : Nat} :
      StockLazyRouteEnv.Running R k C site tag F → Cmd R k C

inductive Action (R : Root) (k : Nat) (C : Frame) where
  | go : Cmd R k C → Action R k C
  | ready : StockReadyAll.Cmd k C → Action R k C
  | scopedFresh : StockLazyQuantRun.FreshAction R k C → Action R k C
  | directFork {F : Frame} {site : Site} {a b : E} :
      StockLazyRouteFork.Fork R k C F site 0 a b → Action R k C
  | dualFork {F : Frame} {site : Site} {a b : E} :
      StockLazyDualFork.Plan R k C F site a b → Action R k C
  | existential {F : Frame} {site : Site} :
      StockLazyEigenCompile.SelectedExL R k F site → StockReadyAll.Env k C F → Action R k C
  | specialization {F : Frame} {site : Site} :
      GuardRequest → StockLazyRouteEnv.Running R k C site 0 F → Action R k C
  | defer {F : Frame} {h : Handle R k F} : Leaf h → StockReadyAll.Env k C F → Action R k C
  | prior : StockLazyRun.Action R k C → Action R k C
  | held : Option Head → Why → Site → Cmd R k C → Action R k C
  | heldRoute {F : Frame} {site : Site} {tag : Nat} :
      StockLazyRouteEnv.Action R k C site tag F → Action R k C

def signedFm {R : Root} {k : Nat} {F : Frame} (h : Handle R k F) (a : Fm) : E :=
  form (nominal h.source.cursor.binders) a

def directRoute {R : Root} {k : Nat} {C F : Frame} {u : Handle R k F}
    (p : SealedHead R k F u) (g : StockReadyAll.Env k C F) (tag : Head) :
    Action R k C :=
  match p.suspended.choose 0 with
  | some ⟨_,s⟩ => .go (.route (StockLazyRouteEnv.start s g))
  | none => .held (some tag) .badPlan u.source.path (.source u g)

def execReadySource {R : Root} {k : Nat} {C F : Frame}
    (h : Handle R k F) (g : StockReadyAll.Env k C F) : Action R k C :=
  match classify h.source.cursor.proof with
  | none =>
    match Leaf.prepare h with
    | none => .held none .materialHeader h.source.path (.source h g)
    | some mat => .defer mat g
  | some tag =>
    let held why := Action.held (some tag) why h.source.path (.source h g)
    match tag with
    | .id | .botL =>
      match StockLazyTerminal.prepare h with
      | none => held .badPlan
      | some t => .ready (t.enter g)
    | .cut => held .ambientCut
    | .allR => held .missingFamily
    | _ =>
      match prepare h with
      | none => held .badPlan
      | some p =>
        match tag with
        | .andR =>
          match h.source.header.suc.head? with
          | some (.and a b) =>
            match StockLazyRouteFork.fromHead (a:=signedFm h a) (b:=signedFm h b) p g with
            | some fork => .directFork fork
            | none => held .notDirectFork
          | _ => held .badPlan
        | .impL =>
          match h.source.header.ant.head? with
          | some (.imp a b) =>
            match StockLazyDualFork.fromHead (a:=signedFm h a) (b:=.neg (signedFm h b)) p g with
            | some fork => .dualFork fork
            | none => held .nonNeutralOpening
          | _ => held .badPlan
        | .orL =>
          match h.source.header.ant.head? with
          | some (.or a b) =>
            match StockLazyDualFork.fromHead (a:=.neg (signedFm h a)) (b:=.neg (signedFm h b)) p g with
            | some fork => .dualFork fork
            | none => held .nonNeutralOpening
          | _ => held .badPlan
        | .allL | .exR =>
          match p.guard,p.suspended.choose 0 with
          | some q,some ⟨_,r⟩ => .specialization q (StockLazyRouteEnv.start r g)
          | _,_ => held .badPlan
        | .exL =>
          match StockLazyEigenCompile.fromExLHead p with
          | some q => .existential q g
          | none => held .badPlan
        | _ => directRoute p g tag

def liftPrior {R : Root} {k : Nat} {C : Frame} : StockLazyRun.Action R k C → Action R k C
  | .go j | .reveal j => .go (.prior j)
  | a => .prior a

def next {R : Root} {k : Nat} {C : Frame} (hk : 1 < k) : Cmd R k C → Action R k C
  | .source h g => execReadySource h g
  | .route j =>
    match StockLazyRouteEnv.next j with
    | .go q => .go (.route q)
    | .body b => .go (.source b.h b.captured)
    | .held p t env => .heldRoute (.held p t env)
  | .prior p =>
    match p with
    | .source h env =>
      if classify h.source.cursor.proof = some .allR then
        match (prepare h).bind (fun q => StockLazyEigenCompile.fromAllRHead q env) with
        | some selected => .scopedFresh selected.live.next
        | none => .held (some .allR) .badPlan h.source.path (.prior p)
      else liftPrior (StockLazyStructuralRun.next hk p)
    | _ => liftPrior (StockLazyStructuralRun.next hk p)

/-- Rank debt only for direct authored local hops. A blocked/held route
is not a second run, and source or scoped callback may not reset fuel. -/
theorem direct_debt {R : Root} {k : Nat} {C F : Frame} {site : Site} {tag : Nat}
    (x : StockLazyRouteEnv.Running R k C site tag F) :
    match StockLazyRouteEnv.next x with
    | .go j => j.control.hops.length+1 = x.control.hops.length
    | .body _ => x.control.hops = []
    | .held _ _ _ => True := by
  have h := StockLazyRouteEnv.nextStable x
  cases e : StockLazyRouteEnv.next x <;> simp_all


namespace Smoke
open StockLazyLogicalPlan.Smoke

theorem actual23 :
    (fixtures.filterMap (fun r => classify r.original)).length = 23 ∧
    (fixtures.filterMap (fun r => classify r.original)).Nodup := by decide

def observation {R : Root} {k : Nat} {C : Frame} : Action R k C → Option (Site × Site)
  | .dualFork p => some (p.L.tail.body.h.source.path,p.Q.tail.body.h.source.path)
  | _ => none

set_option maxHeartbeats 1200000 in
theorem originalImpL :
    observation (next (by decide) (.source impLH (StockReadyAll.Env.seed _))) =
      some ([0],[1]) := by decide

end Smoke
end StockLazyUnified
