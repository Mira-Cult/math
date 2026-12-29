import SourceProofTransport.Source.StockHigherSetInitialNat
import SourceProofTransport.Source.StockSourceGuardFits
import SourceProofTransport.Source.StockSourceRoofWell

/-! Original constructor's actual higher-set frame with signed live
coordinate, protected older views, and a proper Number layout. -/
namespace StockHigherSetInitialGood
open Z3Source RichGentzen RichGentzen.Signed StockGroundTarget
open StockTheoryLeafEnvelope StockSetMatrixCov StockScopedDescMove
open StockHigherSetFrameBasis StockHigherSetInitialNat
open StockIndOriginalGuardTable StockFiniteFormulaType
open StockSealedRelationTermSelf (Desc)

theorem startGood {R : Root} {path : Site} (s : Sealed R path) {t : SortTy}
    {X Y : E} {C P : Br} {j : Nat}
    (T : Table s.request) (k : 1 < s.request.context.length)
    (inherit : C = P++s.request.target)
    (reln : C[j]? = some (pos (.equality (.set t) X Y)))
    (XL : OK s.request.context.length [] X (.obj (t.level+1)))
    (YR : OK s.request.context.length [] Y (.obj (t.level+1))) :
    ∃ H, start s.request (.set t) X Y C j = some H ∧
      Good s.request.context.length (s.request.context.push (.set t)) C H := by
  let r := s.request
  let k' := r.context.length
  let ν := nominal r.scope
  obtain ⟨H,e,N,HL,HR,V⟩ := startNat T k inherit reln
  have sourceFit := StockSourceRoofWell.frame r.context ν (StockKnownNumberTotal.nominalGround r.scope)
  have closed := StockIndPrepareTotal.groundNominal r
  have l : Fits k' [] (r.context.push (.set t)) H.namesL := by
    rw [HL]
    exact StockNatCovFrame.pushFit sourceFit XL
  have rt : Fits k' [] (r.context.push (.set t)) H.namesR := by
    rw [HR]
    exact StockNatCovFrame.pushFit sourceFit YR
  have inertL : ∀ v i, ClosedAt 0 (H.namesL v i) := by
    rw [HL]
    exact StockNatCovFrame.pushClosed closed (closedOfOK XL)
  have inertR : ∀ v i, ClosedAt 0 (H.namesR v i) := by
    rw [HR]
    exact StockNatCovFrame.pushClosed closed (closedOfOK YR)
  have offset : C.length-r.target.length = P.length := by
    rw [inherit,List.length_append,Nat.add_sub_cancel]
  refine ⟨H,e,⟨k,Ctx.push_length _ _,l,rt,inertL,inertR,N,?_,?_⟩⟩
  · intro v vAt
    rw [V] at vAt
    rcases List.mem_cons.mp vAt with main | old
    · subst v
      refine ⟨by simp,Nat.le_refl _,?_,?_,?_⟩
      · rw [HL,StockNominalShells.pushHere]
      · rw [HR,StockNominalShells.pushHere]
      · simp only [Nat.sub_self,Desc.raise,Nat.zero_add]
        exact .read XL YR (by simpa only [Nat.zero_add] using reln)
    · obtain ⟨⟨u,i,ix⟩,mem,form⟩ := List.mem_filterMap.mp old
      obtain ⟨q,own,role⟩ := List.mem_filterMap.mp mem
      cases uq : q.coordinate with
      | left l | right l => simp [uq] at role
      | guard b i' =>
        have eq : (b,i',q.index) = (u,i,ix) := Option.some.inj (by simpa only [uq] using role)
        cases eq
        cases u with
        | nat => simp [oldView] at form
        | set u =>
          let Z := ν (.set u) i
          have vv : v = ⟨.set u,(if (.set u : SortTy) = .set t then i+1 else i),Z,Z,C.length,
              .read Z Z ((C.length-r.target.length)+q.index)⟩ :=
            (Option.some.inj (by simpa only [oldView] using form)).symm
          subst v
          have qrole := StockSourceGuardFits.original s own uq
          have ZOK := sourceFit (.set u) i qrole.1 qrole.2
          have face : C[P.length+q.index]? = some (pos (.equality (.set u) Z Z)) := by
            rw [inherit,StockPreparedNatPair.hereOrOld,(physical T own).2,T.every q own _ _ uq]
            rfl
          have transport {W : E} :
              StockNominalShells.push ν (.set t) W (.set u)
                (if (.set u : SortTy) = .set t then i+1 else i) = Z := by
            by_cases h : (.set u : SortTy) = .set t
            · have d : u = t := SortTy.set.inj h
              subst u
              rw [ite_eq_left h,StockNominalShells.pushOlder]
            · rw [ite_eq_right h,StockNominalShells.pushOther _ _ _ _ _ h]
          refine ⟨by simp,Nat.le_refl _,?_,?_,?_⟩
          · rw [HL]; exact transport.symm
          · rw [HR]; exact transport.symm
          · simp only [Nat.sub_self,Desc.raise,Nat.zero_add,offset]
            exact .read ZOK ZOK (by simpa only [Nat.zero_add] using face)
  · intro u i fit here
    have allow : r.context.allows (.set u) = true := by rwa [Ctx.allows_push] at fit
    rw [Z3Source.OpenWf.depth allow] at here
    by_cases same : (.set u : SortTy) = .set t
    · have y : u = t := SortTy.set.inj same
      subst u
      cases i with
      | zero => exact ⟨_,by rw [V]; exact List.Mem.head _,rfl,rfl⟩
      | succ i =>
        have old : i < r.context.depth (.set t) := by simpa [Z3Source.under] using here
        obtain ⟨p,M,tag⟩ := T.found (.set t) i allow old
        have E : (.set t,i,p.index) ∈ keys r := List.mem_filterMap.mpr ⟨p,M,by rw [tag]⟩
        refine ⟨⟨.set t,i+1,ν (.set t) i,ν (.set t) i,C.length,
          .read (ν (.set t) i) (ν (.set t) i) ((C.length-r.target.length)+p.index)⟩,?_,rfl,rfl⟩
        rw [V]
        apply List.Mem.tail
        exact List.mem_filterMap.mpr ⟨_,E,by simp [oldView,r,ν]⟩
    · have old : i < r.context.depth (.set u) := by simpa [Z3Source.under,show u ≠ t from fun h => same (congrArg SortTy.set h)] using here
      obtain ⟨p,M,tag⟩ := T.found (.set u) i allow old
      have E : (.set u,i,p.index) ∈ keys r := List.mem_filterMap.mpr ⟨p,M,by rw [tag]⟩
      refine ⟨⟨.set u,i,ν (.set u) i,ν (.set u) i,C.length,
        .read (ν (.set u) i) (ν (.set u) i) ((C.length-r.target.length)+p.index)⟩,?_,rfl,rfl⟩
      rw [V]
      apply List.Mem.tail
      exact List.mem_filterMap.mpr ⟨_,E,by simp [oldView,same,r,ν]⟩

end StockHigherSetInitialGood
