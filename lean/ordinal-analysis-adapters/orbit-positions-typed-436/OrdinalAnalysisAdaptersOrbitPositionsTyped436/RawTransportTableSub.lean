import OrdinalAnalysisAdaptersOrbitPositionsTyped436.RawTransportTableSyntax
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false
namespace NativeLongAsk.IterativeCollapseTerms
open IterativeCollapseTypes OrderPotential OrderFormation OrderGradedTyping NativeLazyReceipt
open NativeQuery.NativeSelectedSemantics

theorem rawMapsSub (A B : Ty) (x y : Term) (s : Nat→Term) : (rawMaps A B x y).sub s=rawMaps A B (x.sub s) (y.sub s) := by
  simp only [rawMaps,rawRecordSub,List.map_cons,List.map_nil]
theorem rawForwardSub (A B : Ty) (x : Term) (s : Nat→Term) : (rawForward A B x).sub s=rawForward A B (x.sub s) := rawProjectSub _ _ _ _ _ (by simp [mapFields])
theorem rawReverseSub (A B : Ty) (x : Term) (s : Nat→Term) : (rawReverse A B x).sub s=rawReverse A B (x.sub s) := rawProjectSub _ _ _ _ _ (by simp [mapFields])

theorem rawForwardLookupSub (A B : Ty) (x : Term) (s : Nat→Term) : (rawForwardLookup A B x).sub s=rawForwardLookup A B (x.sub s) := by
  simp only [rawForwardLookup,Term.sub,rawForwardSub,termSubLift];rfl
theorem rawReverseLookupSub (A B : Ty) (x : Term) (s : Nat→Term) : (rawReverseLookup A B x).sub s=rawReverseLookup A B (x.sub s) := by
  simp only [rawReverseLookup,Term.sub,rawReverseSub,termSubLift];rfl

theorem rawLocalMapsAtSub (Ps As Pt At : Ty) (m n x : Term) (s : Nat→Term) :
    (rawLocalMapsAt Ps As Pt At m n x).sub s=rawLocalMapsAt Ps As Pt At (m.sub s) (n.sub s) (x.sub s) := by
  simp only [rawLocalMapsAt,rawMapsSub,rawLocalMapAtSub,rawReverseLookupSub,rawForwardLookupSub]

theorem rawDefaultMapTableSub (Ps As Pt At : Ty) (m n : Term) (s : Nat→Term) :
    (rawDefaultMapTable Ps As Pt At m n).sub s=rawDefaultMapTable Ps As Pt At (m.sub s) (n.sub s) := by
  simp only [rawDefaultMapTable,Term.sub,rawMapsSub,rawPackageFieldSub Pt At _ 8 _ _ (by decide),rawPackageFieldSub Ps As _ 8 _ _ (by decide),termSubRen,termRenSub,Term.upSub,termRen_comp]

theorem rawExtendMapsAtSub (Ps As Pt At : Ty) (m n b x : Term) (s : Nat→Term) :
    (rawExtendMapsAt Ps As Pt At m n b x).sub s=rawExtendMapsAt Ps As Pt At (m.sub s) (n.sub s) (b.sub s) (x.sub s) := by
  simp only [rawExtendMapsAt,Term.sub,rawChooseSub,rawEqZeroSub,rawLocalMapsAtSub,termSubLift];rfl

theorem rawTransportTableSub (Ps As Pt At : Ty) (t m n : Term) (s : Nat→Term) :
    (rawTransportTable Ps As Pt At t m n).sub s=rawTransportTable Ps As Pt At (t.sub s) (m.sub s) (n.sub s) := by
  simp only [rawTransportTable,rawTransportLeaf,rawTransportSucc,rawTransportLimit,Term.sub,appsSub,List.map_cons,List.map_nil,
    rawExtendMapsAtSub,rawDefaultMapTableSub,termSubRen,termRenSub,Term.upSub,termRen_comp];rfl

theorem rawRecordTySub (l : List Ty) (xs : List Term) (s : Nat→Ty) :
    (rawRecord l xs).tySub s=rawRecord (l.map (fun a=>a.sub s)) (xs.map (fun t=>t.tySub s)) := by
  unfold rawRecord
  have h (a : Ty) : (a.ren (·+1)).sub (Ty.upSub s)=(a.sub s).ren (·+1) := by rw [Ty.sub_ren,Ty.ren_sub];rfl
  simp only [Term.tySub,arrowsSub,appsTySub,List.map_map,Function.comp_def,h,termTySubTermRen,termTySubLift,Ty.upSub]
  rfl

theorem rawMapsTySub (A B : Ty) (x y : Term) (s : Nat→Ty) :
    (rawMaps A B x y).tySub s=rawMaps (A.sub s) (B.sub s) (x.tySub s) (y.tySub s) := by
  simp only [rawMaps,mapFields,rawRecordTySub,List.map_cons,List.map_nil,Ty.sub]
theorem rawForwardTySub (A B : Ty) (x : Term) (s : Nat→Ty) :
    (rawForward A B x).tySub s=rawForward (A.sub s) (B.sub s) (x.tySub s) := by
  simp only [rawForward,mapFields,rawProjectTySub,List.map_cons,List.map_nil,Ty.sub]
theorem rawReverseTySub (A B : Ty) (x : Term) (s : Nat→Ty) :
    (rawReverse A B x).tySub s=rawReverse (A.sub s) (B.sub s) (x.tySub s) := by
  simp only [rawReverse,mapFields,rawProjectTySub,List.map_cons,List.map_nil,Ty.sub]

theorem rawForwardLookupTySub (A B : Ty) (x : Term) (s : Nat→Ty) :
    (rawForwardLookup A B x).tySub s=rawForwardLookup (A.sub s) (B.sub s) (x.tySub s) := by
  simp only [rawForwardLookup,Term.tySub,rawForwardTySub,termTySubTermRen,closedCNSub]
theorem rawReverseLookupTySub (A B : Ty) (x : Term) (s : Nat→Ty) :
    (rawReverseLookup A B x).tySub s=rawReverseLookup (A.sub s) (B.sub s) (x.tySub s) := by
  simp only [rawReverseLookup,Term.tySub,rawReverseTySub,termTySubTermRen,closedCNSub]

theorem rawLocalMapsAtTySub (Ps As Pt At : Ty) (m n x : Term) (s : Nat→Ty) :
    (rawLocalMapsAt Ps As Pt At m n x).tySub s=rawLocalMapsAt (Ps.sub s) (As.sub s) (Pt.sub s) (At.sub s) (m.tySub s) (n.tySub s) (x.tySub s) := by
  simp only [rawLocalMapsAt,rawMapsTySub,rawLocalMapAtTySub,rawReverseLookupTySub,rawForwardLookupTySub]

theorem rawDefaultMapTableTySub (Ps As Pt At : Ty) (m n : Term) (s : Nat→Ty) :
    (rawDefaultMapTable Ps As Pt At m n).tySub s=rawDefaultMapTable (Ps.sub s) (As.sub s) (Pt.sub s) (At.sub s) (m.tySub s) (n.tySub s) := by
  simp only [rawDefaultMapTable,Term.tySub,rawMapsTySub,rawPackageFieldTySub,termTySubTermRen,closedCNSub]

theorem mapsTySub (A B : Ty) (s : Nat→Ty) : (Maps A B).sub s=Maps (A.sub s) (B.sub s) := by
  simp only [Maps,recordSub,List.map_cons,List.map_nil,Ty.sub]
theorem mapTableTySub (A B : Ty) (s : Nat→Ty) : (MapTable A B).sub s=MapTable (A.sub s) (B.sub s) := by
  simp only [MapTable,Ty.sub,closedCNSub,mapsTySub]

theorem rawExtendMapsAtTySub (Ps As Pt At : Ty) (m n b x : Term) (s : Nat→Ty) :
    (rawExtendMapsAt Ps As Pt At m n b x).tySub s=rawExtendMapsAt (Ps.sub s) (As.sub s) (Pt.sub s) (At.sub s) (m.tySub s) (n.tySub s) (b.tySub s) (x.tySub s) := by
  simp only [rawExtendMapsAt,Term.tySub,rawChooseTySub,rawEqZeroTySub,rawLocalMapsAtTySub,termTySubTermRen,closedCNSub,mapsTySub]

theorem rawTransportTableTySub (Ps As Pt At : Ty) (t m n : Term) (s : Nat→Ty) :
    (rawTransportTable Ps As Pt At t m n).tySub s=rawTransportTable (Ps.sub s) (As.sub s) (Pt.sub s) (At.sub s) (t.tySub s) (m.tySub s) (n.tySub s) := by
  simp only [rawTransportTable,rawTransportLeaf,rawTransportSucc,rawTransportLimit,Term.tySub,appsTySub,List.map_cons,List.map_nil,
    rawExtendMapsAtTySub,rawDefaultMapTableTySub,termTySubTermRen,closedCNSub,mapTableTySub,Ty.sub]

#print axioms rawTransportTableSub
#print axioms rawTransportTableTySub
end NativeLongAsk.IterativeCollapseTerms
