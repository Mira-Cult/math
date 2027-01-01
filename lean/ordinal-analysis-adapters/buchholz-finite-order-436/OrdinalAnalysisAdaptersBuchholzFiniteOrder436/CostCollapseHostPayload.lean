import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.HenkinCostCollapseHost
import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.CostCanonicalGradeCut
import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.DecoratedWordHost
set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace FiniteTrace.LazyFlat
open Aperture.Bridge Aperture.Code Aperture.KB Aperture.Batch Aperture.PRA.Packed
open FiniteTrace.OperatorCertificate StructuralMajorant LazyMajorant
open StructuralTrace (Tag)
open ClassicalBuchholz.DecoratedWordNumeric
open FiniteTrace.LazyNumeric
open FiniteOrderAnalysis.HenkinRelativeWordOrder.NumericInterpretation
open Aperture.PRA (at1 at2 at3 Z O)
noncomputable section

theorem mapPack (f : PR 1) (xs : List Nat) : mapM f (pack xs)=pack (xs.map (at1 f)) := by
  induction xs with
  | nil=>exact mapNilM f
  | cons a xs ih=>rw [packConsNat,mapConsM,ih,List.map_cons,←packConsNat]

def payloadList (xs : List Nat) : Mark→List Nat
  | ⟨.fixed _,_⟩=>[]
  | ⟨.indices l,_⟩=>l.map (readSupport xs)

theorem normalizedPayload (xs : List Nat) (m : Mark) :
    at1 markPayloadPR (normalizedMark xs m)=pack (payloadList xs m) := by
  rcases m with ⟨t,r⟩
  cases t <;> simp only [markPayloadPR,at1,Aperture.PRA.chooseE,condIf,fieldE',
    Aperture.PRA.Equations.proj,Aperture.PRA.Equations.zero,Aperture.PRA.push,Fin.cases_zero,
    normalizedMark,normalizedTag,payloadList,←nodeModelNat,fieldNodeListM,List.getElem?_cons_zero,
    List.getElem?_cons_succ,Option.getD_some,litNat,show (Z:Nat)=0 from rfl,show (1:Nat)≠0 by decide,ite_true,ite_false]
  rfl

theorem normalizedShape (xs : List Nat) (m : Mark) :
    at1 canonicalMarkPR (normalizedMark xs m)=normalizedMark xs m := by
  rcases m with ⟨t,r⟩
  cases t <;> simp only [canonicalMarkPR,canonicalReceiptPR,at1,Aperture.PRA.chooseE,condIf,mkPRE,
    List.map_cons,List.map_nil,Aperture.PRA.oneE,fieldE',Aperture.PRA.Equations.proj,Aperture.PRA.push,Fin.cases_zero,
    normalizedMark,normalizedTag,receiptCode,←nodeModelNat,fieldNodeListM,List.getElem?_cons_zero,
    List.getElem?_cons_succ,Option.getD_some,litNat,show (Z:Nat)=0 from rfl,show (1:Nat)≠0 by decide,ite_true,ite_false]

theorem normalizedValid (xs : List Nat) {e : Aperture.Pure.S} {p : Path} {last : Receipt}
    (h : check xs.length (.root (emit e)) p last=true) (a : Nat) :
    at2 (costValidPR (exprCode (emit e))) a (normalizedPath xs p)=1 := by
  unfold costValidPR at2
  rw [Aperture.PRA.Packed.eqIfE']
  simp only [Aperture.PRA.oneE,Aperture.PRA.Equations.proj,Aperture.PRA.push,Fin.cases_zero,Fin.cases_succ,
    show (1:Fin 2)=Fin.succ 0 by rfl]
  change (if mapM canonicalMarkPR (normalizedPath xs p)=normalizedPath xs p then
    at1 (rootValidPR (exprCode (emit e))) (normalizedPath xs p) else Z)=1
  have hshape : mapM canonicalMarkPR (normalizedPath xs p)=normalizedPath xs p := by
    unfold normalizedPath
    rw [mapPack,List.map_map]
    congr 1
    apply List.map_congr_left
    intro m hm
    exact normalizedShape xs m
  rw [ite_eq_left hshape]
  exact normalizedRootValid xs e p last h

theorem endpointCostValid (e a : Nat) : at2 (costValidPR e) a 0=1 := by
  unfold costValidPR at2
  rw [Aperture.PRA.Packed.eqIfE']
  simp only [Aperture.PRA.oneE,Aperture.PRA.Equations.proj,Aperture.PRA.push,Fin.cases_zero,Fin.cases_succ,
    show (1:Fin 2)=Fin.succ 0 by rfl]
  change (if mapM canonicalMarkPR (Z:Nat)=Z then at1 (rootValidPR e) Z else Z)=1
  rw [mapNilM,ite_eq_left rfl]
  exact endpointValidHost e

theorem normalizedSupport (xs : List Nat) (p : Path) (a : Nat) :
    at2 costSupportPR a (normalizedPath xs p)=1↔∃ m∈p,a∈payloadList xs m := by
  unfold costSupportPR at2
  simp only [Aperture.PRA.twoE,Aperture.PRA.oneE,Aperture.PRA.Equations.proj,Aperture.PRA.push,Fin.cases_zero,
    Fin.cases_succ,show (1:Fin 2)=Fin.succ 0 by rfl]
  change ModelSyntax.support a (mapM markPayloadPR (normalizedPath xs p))=1↔_
  rw [normalizedPath,mapPack,List.map_map]
  have e : p.map (at1 markPayloadPR ∘ normalizedMark xs)=p.map (pack ∘ payloadList xs) :=
    List.map_congr_left (fun m _=>normalizedPayload xs m)
  rw [e,←List.map_map]
  simp only [Host.supportExact,List.mem_map]
  constructor
  · rintro ⟨ys,⟨m,hm,rfl⟩,h⟩
    exact ⟨m,hm,h⟩
  · rintro ⟨m,hm,h⟩
    exact ⟨payloadList xs m,⟨m,hm,rfl⟩,h⟩

theorem pathIndexAllowed (xs : List Nat) {c : CostD} {p : Path} {last : Receipt}
    (h : check xs.length c p last=true) : ∀ m∈p,TagAllowedIndices xs m.tag := by
  induction p generalizing c with
  | nil=>simp
  | cons m p ih=>
    simp only [check] at h
    cases e:child xs.length c m with
    | none=>simp [e] at h
    | some d=>
      simp only [e] at h
      intro b hb
      rcases List.mem_cons.mp hb with rfl|hb
      · exact childIndices e
      · exact ih h b hb

theorem payloadCoverage (xs : List Nat) {c : CostD} {p : Path} {last : Receipt}
    (h : check xs.length c p last=true)
    (cov : StructuralTrace.covers xs.length (erase p)=true) (a : Nat) :
    at2 costSupportPR a (normalizedPath xs p)=1↔a∈xs := by
  rw [normalizedSupport]
  constructor
  · rintro ⟨m,hm,ha⟩
    have guard:=pathIndexAllowed xs h m hm
    rcases m with ⟨t,r⟩
    cases t with
    | fixed=>contradiction
    | indices l=>
      obtain ⟨i,hi,rfl⟩:=List.mem_map.mp ha
      have hi':i<xs.length := guard i hi
      unfold readSupport
      rw [List.getElem?_eq_getElem hi']
      exact List.getElem_mem _
  · intro ha
    obtain ⟨i,hi,he⟩:=List.mem_iff_getElem.mp ha
    have hmem := List.all_eq_true.mp cov i (List.mem_range.mpr hi)
    have hm : i∈StructuralTrace.marksSupport (erase p) := List.contains_iff_mem.mp hmem
    simp only [StructuralTrace.marksSupport,List.mem_flatMap,erase,List.mem_map] at hm
    obtain ⟨_,⟨m,hm,rfl⟩,hi'⟩:=hm
    refine ⟨m,hm,?_⟩
    rcases m with ⟨t,r⟩
    cases t with
    | fixed=>contradiction
    | indices l=>
      apply List.mem_map.mpr
      refine ⟨i,hi',?_⟩
      unfold readSupport
      rw [List.getElem?_eq_getElem hi]
      exact he

#print axioms normalizedValid
#print axioms payloadCoverage
end
end FiniteTrace.LazyFlat
