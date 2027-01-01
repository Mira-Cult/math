import ParameterFreeReadersPhysical.ModeCorrespondence
import ParameterFreeReadersPhysicalRank.CPS.NamedPoolAlignment
import ParameterFreeReadersPhysicalRank.CPS.TypedPhysicalCompilation
import ParameterFreeReadersPhysicalRank.CPS.NamedInferComplete
import ParameterFreeReadersPhysicalRank.CPS.PositiveObservation
import ParameterFreeReadersRank.VeblenWitness.TreeRankMono
import GradedClocks.ClosedOpening.StaticObservationExact

namespace ParameterFreeReaders.PhysicalPlacement
open Aperture.Graded.Port Aperture.Graded.ParametricRealize Aperture.Tier
set_option autoImplicit false

theorem alignedModeCoherent {m n : Nat} {base : Bool} {ctx : List PoolMark} {ns : List Nat}
    {Γ : List Aperture.Tier.Ty} {ir : IR}
    (a : PoolAligned n ns Γ ctx) (h : ir.checkedCore false m n base ctx)
    (hs : ir.noShadow ns) : ir.modeCoherent ns ctx := by
  induction ir generalizing n base ctx ns Γ with
  | var i b=>exact fun _ hj=>(a.lookup hj).1
  | lam i b t ih=>exact ih (a.lam hs.1 h.2.2.1.1) h.2.2.2 hs.2
  | app f x ihf ihx=>exact ⟨ihf a h.2.2.1 hs.1,ihx a h.2.2.2.1 hs.2⟩
  | gen s t ih=>
    cases s with
    | false=>exact ih a.raise h.2.2 hs
    | true=>exact ih a.freeze h.2.2 hs
  | spec t b ih=>exact ih a h.2.2.2.1 hs
  | port t ih=>
    exact ⟨ih a h.2.2.2.2.1 hs,fun j hj=>a.port j (findMarkSlot hj)⟩
  | endMark=>exact fun j hj=>a.port j (findMarkSlot hj)
  | draw=>exact False.elim (by have hh:=h.2.1; contradiction)
  | num | recur | prim=>exact False.elim h.2

#print axioms alignedModeCoherent

open Aperture Aperture.Tree Aperture.Pure Aperture.Pure.LazyCPS
open Aperture.Graded Aperture.Graded.Port Aperture.Graded.ParametricRealize Aperture.Tier
open Aperture.Bridge Ordinal
open ParameterFreeReaders.VeblenWitness
set_option autoImplicit false

/-- Actual physical simulation of every observed pure tree of the
generic closed typed PR reader compiler. The finite allowance is
enlarged to include the ordinary typed realization's bound. -/
theorem TypedPhysicalCompilation.observation {m : Nat} {p : PR 3} {t : Term}
    (C : TypedPhysicalCompilation m p t) {tree : Tree Nat}
    (obs : Sees (code (PRSource.elaborate p t) Pure.T.var (.lam .z)) tree) :
    ∃ d, C.width≤d ∧ ∃ root : Static m d (Plan.initial C.plan.height),
      ∃ hs : Stops (strategyRules root) Graded.start,
        branch ParametricRealize.visible Graded.start (accessible hs)=tree ∧
        BoardShows m d Graded.start tree := by
  let c:=churchWithDispatcher p C.source
  let target:=physicalTarget p C.source
  have hCh:=churchWithDispatcherChecked p m C.source C.sourceChecked
  obtain ⟨hc,hf⟩:=cpsSeedChecked hCh (c.maxName+1)
  have hf' : target.form=.out := hf
  have hs : target.noShadow []:=cpsSeedShadow (churchWithDispatcherShadow p C.source) (c.maxName+1) (Nat.lt_succ_self _)
  have ha:=PoolAligned.root
  have hMode:=alignedModeCoherent ha hc hs
  obtain ⟨w,hw,ht⟩:=inferFastComplete target m 0 false [.port] [] [] hc hs ha
  obtain ⟨a,u,D⟩:=w
  have ht' : a=.ground := by change a=target.form.view at ht; rw [hf'] at ht; exact ht
  subst a
  have hElab : DirectIR.pureErase [] target=some u := DirectIR.inferredPure target [] [] _ hw
  have hPure : u=code (PRSource.elaborate p t) Pure.T.var (.lam .z) :=
    Option.some.inj (hElab.symm.trans C.pureErasure)
  have hi : inferFactor [] [] target=some (.ground,Tier.Factor.factor D) := by
    rw [←inferFactorExact,hw]
    rfl
  obtain ⟨_,hcol,eqMode⟩:=modeCorrespondence (q:=Plan.initial C.plan.height) hf.symm hc hMode C.actualFactor hi
  let d:=max C.width (3*Scan.height D+6)
  let root:=C.certificate.emitAt (d:=d) (Nat.le_max_left ..)
  have hRoot : root.mode=modeErase id 0 (Tier.Factor.factor D) hcol := by
    rw [show root.mode=C.plan.modeAt (Plan.initial C.plan.height) from C.certificate.emittedMode _]
    exact eqMode.symm
  obtain ⟨hStops,hTree,hBoard⟩:=physicalObservationExact D hcol (Nat.le_max_right ..) root hRoot (hPure.symm ▸ obs)
  exact ⟨d,Nat.le_max_left ..,root,hStops,hTree,hBoard⟩

/-- Both selected actual rank and all-choice board lower bounds for
arbitrary observations of the real PR source compiler. -/
theorem TypedPhysicalCompilation.rankTransfer {m : Nat} {p : PR 3} {t : Term}
    (C : TypedPhysicalCompilation m p t) {tree : Tree Nat}
    (obs : Sees (code (PRSource.elaborate p t) Pure.T.var (.lam .z)) tree) :
    ∃ d, C.width≤d ∧ ∃ root : Static m d (Plan.initial C.plan.height),
      ∃ hs : Stops (strategyRules root) Graded.start,
        ordinalRank (branch ParametricRealize.visible Graded.start (accessible hs))=ordinalRank tree ∧
        ∀ full : Bool, ordinalRank tree≤ordinalRank (branch (fun op=>full || boardPrompt op)
          Graded.start (accessible (boardStops m d))) := by
  obtain ⟨d,hw,root,hs,hTree,hBoard⟩:=C.observation obs
  exact ⟨d,hw,root,hs,by rw [hTree],fun full=>ordinalRankMono (hBoard.rankLower (accessible (boardStops m d)) full)⟩

open ParameterFreeReaders.Buchholz in
theorem positiveReaderPhysicalRank (m k : Nat) (hm : 0<m) (hk : 0<k) :
    ∃ d p, ∃ root : Static m d (Plan.initial p),
      ∃ hs : Stops (strategyRules root) Graded.start,
        let tree := actualQueryTree (positiveReaderOp m k)
          (closedReader_accessible (positiveReaderLevel m k hm).typed (positiveReaderOp m k))
        ordinalRank (branch ParametricRealize.visible Graded.start (accessible hs))=ordinalRank tree ∧
        ∀ full : Bool, ordinalRank tree≤ordinalRank (branch (fun op=>full || boardPrompt op)
          Graded.start (accessible (boardStops m d))) := by
  obtain ⟨C⟩ := positiveReaderPhysical m k hm
  obtain ⟨d,_,root,hs,hRank,hLower⟩ := C.rankTransfer (positiveCPSObservation m k hm hk)
  exact ⟨d,C.plan.height,root,hs,hRank,hLower⟩

open ParameterFreeReaders.Buchholz in
theorem cutReaderPhysicalRank {m k : Nat} (c : CutTIProgram m k) :
    ∃ d p, ∃ root : Static m d (Plan.initial p),
      ∃ hs : Stops (strategyRules root) Graded.start,
        let tree:=actualQueryTree (cutReaderOp m k)
          (closedReader_accessible c.readerLevel.typed (cutReaderOp m k))
        ordinalRank (branch ParametricRealize.visible Graded.start (accessible hs))=ordinalRank tree ∧
        ∀ full : Bool, ordinalRank tree≤ordinalRank (branch (fun op=>full || boardPrompt op)
          Graded.start (accessible (boardStops m d))) := by
  obtain ⟨C⟩ := cutReaderPhysical c
  obtain ⟨d,_,root,hs,hRank,hLower⟩ := C.rankTransfer (cutCPSObservation c)
  exact ⟨d,C.plan.height,root,hs,hRank,hLower⟩

#print axioms TypedPhysicalCompilation.observation
#print axioms TypedPhysicalCompilation.rankTransfer
#print axioms positiveReaderPhysicalRank
#print axioms cutReaderPhysicalRank
end ParameterFreeReaders.PhysicalPlacement
