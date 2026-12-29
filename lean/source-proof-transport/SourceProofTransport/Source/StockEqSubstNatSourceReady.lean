import SourceProofTransport.Source.StockEqSubstSourcePorts
import SourceProofTransport.Source.StockNatChangeIngress
import SourceProofTransport.Source.StockNatCovOfFrame
import SourceProofTransport.Source.StockAllTheoryDirect

/-! Original arbitrary Nat EqSubst motives through the actual strict
provider: seal, exact three signed positions, literal opened +Rel, plan. -/
namespace StockEqSubstNatSourceReady
open Z3Source RichGentzen RichGentzen.Signed
open StockTheoryLeafEnvelope StockShapeWell StockFiniteFormulaType
open StockNatCovFrame StockNatChangeIngress StockEqSubstSourcePorts StockLocalNumberCheck
open StockNatMatrixCov (atPort)
open StockNatCovInduction (Ports)
open StockGroundSource (formSubst)

def anchor (r : Request) := r.ports.length-3

theorem channels {r : Request} {x y : NumTm} {a : Fm} (h : Original r .nat (.num x) (.num y) a) :
    let n := anchor r
    let ν := nominal r.scope
    let e := (tail .nat (.num x) (.num y) a ν n)
    r.ports[n]? = e[0]? ∧ r.ports[n+1]? = e[1]? ∧ r.ports[n+2]? = e[2]? ∧
      r.target[n]? = some (pos (.equality .nat (num ν x) (num ν y))) ∧
      r.target[n+1]? = some (pos (form ν (a.subst .nat 0 (.num x)))) ∧
      r.target[n+2]? = some (neg (form ν (a.subst .nat 0 (.num y)))) := by
  obtain ⟨P,G⟩ := h.tags
  let ν := nominal r.scope
  let e := tail .nat (.num x) (.num y) a ν P.length
  have idx : anchor r = P.length := by
    unfold anchor
    rw [G,List.length_append]
    change P.length+3-3 = P.length
    omega
  let E0 : Port := ⟨P.length,.equalityInput,.left 0,pos (.equality .nat (num ν x) (num ν y))⟩
  let E1 : Port := ⟨P.length+1,.subjectInput,.left 1,pos (form ν (a.subst .nat 0 (.num x)))⟩
  let E2 : Port := ⟨P.length+2,.result,.right 0,neg (form ν (a.subst .nat 0 (.num y)))⟩
  have A0 : E0 ∈ r.ports := by rw [G]; exact List.mem_append_right P (List.Mem.head _)
  have A1 : E1 ∈ r.ports := by rw [G]; exact List.mem_append_right P (List.Mem.tail _ (List.Mem.head _))
  have A2 : E2 ∈ r.ports := by rw [G]; exact List.mem_append_right P (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
  dsimp only
  rw [idx]
  refine ⟨?_,?_,?_,(StockIndOriginalGuardTable.physical h.table A0).2,
    (StockIndOriginalGuardTable.physical h.table A1).2,(StockIndOriginalGuardTable.physical h.table A2).2⟩
  · rw [← Nat.add_zero P.length,G,StockPreparedNatPair.hereOrOld]
    rfl
  · rw [G,StockPreparedNatPair.hereOrOld]
  · rw [G,StockPreparedNatPair.hereOrOld]

theorem complete {R : Root} {path : Site} (s : Sealed R path) (x y : NumTm) (a : Fm)
    (rule : s.request.rule = .eqSubst .nat (.num x) (.num y) a)
    (k : 1 < s.request.context.length) :
    ∃ p, p.audit s.request.context.length s.request.target = true ∧
      StockAllTheoryDirect.knownTheory s.request = some ⟨s.request,StockLogicalBase.embed p⟩ := by
  let r := s.request
  let ν := nominal r.scope
  let X := num ν x
  let Y := num ν y
  let GX := E.number X
  let GY := E.number Y
  let E0 := E.eq X Y
  let P := [pos GY,pos E0,pos GX,pos (.conj GY E0)]
  let C := r.target
  let D := P ++ C
  let n := anchor r
  have h := source s .nat (.num x) (.num y) a rule
  obtain ⟨p0,p1,p2,e0,e1,e2⟩ := channels h
  have A := StockSourceRoofWell.frame r.context ν (StockKnownNumberTotal.nominalGround r.scope)
  have tx : OK r.context.length [] X (.obj 0) := A.obj k h.left
  have ty : OK r.context.length [] Y (.obj 0) := A.obj k h.right
  have wfC := StockSourceRoofWell.issued s k
  have gx := number k tx
  have gy := number k ty
  have eq := OK.eq tx ty
  have wd : well r.context.length D = true :=
    well_iff.mpr (consPos (consPos (consPos (consPos (well_iff.mp wfC) (.conj gy eq)) gx) eq) gy)
  have start : Gate r X Y D P := ⟨h.table,k,rfl,tx,ty,rfl,rfl,rfl⟩
  obtain ⟨old,_,frameRun,G⟩ := legacyGate start
  let H := moved r X Y D old
  have left : form ν (a.subst .nat 0 (.num x)) = form H.namesL a := by
    exact (formSubst ν 0 (.num x) a rfl).trans
      (congrArg (fun m => form m a) (StockNatCovBinders.pushEq ν .nat X).symm)
  have right : form ν (a.subst .nat 0 (.num y)) = form H.namesR a := by
    exact (formSubst ν 0 (.num y) a rfl).trans
      (congrArg (fun m => form m a) (StockNatCovBinders.pushEq ν .nat Y).symm)
  have ports : Ports H a D (n+5) (n+6) := by
    constructor
    · change (P++C)[n+5]? = some (pos (form H.namesL a))
      rw [show n+5 = P.length+(n+1) by change n+5 = 4+(n+1); omega,StockPreparedNatPair.hereOrOld,← left]
      exact e1
    · change (P++C)[n+6]? = some (neg (form H.namesR a))
      rw [show n+6 = P.length+(n+2) by change n+6 = 4+(n+2); omega,StockPreparedNatPair.hereOrOld,← right]
      exact e2
  obtain ⟨plan,t,gen,run,check⟩ := StockNatCovOfFrame.solveOriginalScope G wd h.matrix ports
  let out := Tree.andT GX (.conj GY E0) (.andT GY E0 t)
  have root : pos (.conj GX (.conj GY E0)) ∈ C := List.mem_iff_getElem?.mpr ⟨n,e0⟩
  have inner := andTChecked (show pos (.conj GY E0) ∈ pos GX::pos (.conj GY E0)::C from
    List.Mem.tail _ (List.Mem.head _)) (Bool.and_eq_true_iff.mp check).2
  have audited : out.audit r.context.length C = true := Bool.and_eq_true_iff.mpr ⟨wfC,andTChecked root inner⟩
  have keeps : accept s ⟨r,StockLogicalBase.embed out⟩ = true := by
    change (decide (r = r) && (StockLogicalBase.embed out).audit r.context.length C) = true
    change (decide (r = r) && (well r.context.length C && (StockLogicalBase.embed out).check r.context.length C)) = true
    rw [StockLogicalBase.embed_check]
    exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true rfl,audited⟩
  refine ⟨out,audited,?_⟩
  have hd0 : r.ports[n]? = some ⟨n,.equalityInput,.left 0,pos (.conj GX (.conj GY E0))⟩ := p0
  have hd1 : r.ports[n+1]? = some ⟨n+1,.subjectInput,.left 1,pos (form ν (a.subst .nat 0 (.num x)))⟩ := p1
  have hd2 : r.ports[n+2]? = some ⟨n+2,.result,.right 0,neg (form ν (a.subst .nat 0 (.num y)))⟩ := p2
  have tester : atPort C n (pos (.conj GX (.conj GY E0))) = true := decide_eq_true e0
  let sealed : Sealed r.root r.sourcePath := ⟨r,h.issued⟩
  have authentic : «seal» r.root r.sourcePath = some sealed := by
    unfold «seal»
    split
    · rename_i e
      have bad : none = some r := e.symm.trans h.issued
      cases bad
    · rename_i q e
      have same : q = r := Option.some.inj (e.symm.trans h.issued)
      subst q
      rfl
  have K : StockNatEqSubstGeneric.make sealed = some ⟨r,StockLogicalBase.embed out⟩ := by
    unfold StockNatEqSubstGeneric.make
    change (match r.rule with | .eqSubst .nat (.num _) (.num _) _ => _ | _ => none) = _
    rw [rule]
    rw [show sealed.request = r from rfl]
    simp only [← show n = r.ports.length-3 from rfl,hd0,hd1,hd2]
    change (if Purpose.equalityInput ≠ Purpose.equalityInput ∨ Purpose.subjectInput ≠ Purpose.subjectInput ∨
        Purpose.result ≠ Purpose.result ∨ n ≠ n ∨ n + 1 ≠ n+1 ∨ n+2 ≠ n+2 ∨
        ¬ atPort C n (pos (.conj GX (.conj GY E0))) then none else _) = _
    have pass : ¬(Purpose.equalityInput ≠ Purpose.equalityInput ∨ Purpose.subjectInput ≠ Purpose.subjectInput ∨
        Purpose.result ≠ Purpose.result ∨ n ≠ n ∨ n+1 ≠ n+1 ∨ n+2 ≠ n+2 ∨
          ¬atPort C n (pos (.conj GX (.conj GY E0))) = true) := by simp [tester]
    rw [ite_eq_right pass]
    change (StockNatEqSubstGeneric.frame r X Y D 4).bind _ = _
    change StockNatEqSubstGeneric.frame r X Y D 4 = some H at frameRun
    rw [frameRun]
    change (StockNatMatrixCov.prepare H a D (n+5) (n+6)).bind _ = _
    change StockNatMatrixCov.prepare H a D (n+5) (n+6) = some plan at gen
    rw [gen]
    change (StockNatMatrixCov.solve r.context.length D plan).bind _ = _
    rw [run]
    change (if out.audit r.context.length C && accept sealed ⟨r,StockLogicalBase.embed out⟩ then _ else none) = _
    have ht : accept sealed ⟨r,StockLogicalBase.embed out⟩ = true := keeps
    rw [audited,ht]
    rfl
  unfold StockAllTheoryDirect.knownTheory
  rw [rule]
  change (StockNatEqSubstGeneric.kit r) = _
  unfold StockNatEqSubstGeneric.kit
  rw [authentic]
  change (if r = r then StockNatEqSubstGeneric.make sealed else none) = _
  rw [ite_eq_left rfl,K]

end StockEqSubstNatSourceReady
