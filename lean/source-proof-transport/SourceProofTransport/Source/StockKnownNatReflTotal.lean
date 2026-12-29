import SourceProofTransport.Source.StockPreparedNatPair
import SourceProofTransport.Source.StockAllTheoryDirect

/-! Exact Nat EqRefl provider in the strict all29 policy. Source
admission, target formula typing and role placement are checked
inputs; none is the material provider's successful result. -/
namespace StockKnownNatReflTotal
open Z3Source RichGentzen RichGentzen.Signed
open StockTheoryLeafEnvelope StockNatMatrixCov
open StockKnownNumberTotal StockPreparedNatPair StockLinkedNumberTotal

def numPlan (ν : Names) (c : Ctx) (t : NumTm) : NumPlan :=
  ⟨t,(List.range (c.depth .nat)).map (ν .nat),StockTheoryNatCovKits.selfLayout ν c 0⟩

theorem numPlanDecode (ν : Names) (c : Ctx) (t : NumTm) {i : Nat}
    (hi : i < c.depth .nat) : (numPlan ν c t).decode .nat i = ν .nat i := by
  change ((List.range (c.depth .nat)).map (ν .nat)).getD i .zero = ν .nat i
  simp [List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range hi]

theorem numCongr {ν μ : Names} (t : NumTm)
    (agree : ∀ i ∈ StockScopedNumber.uses t, ν .nat i = μ .nat i) :
    num ν t = num μ t := by
  induction t with
  | var i => exact agree i (by simp [StockScopedNumber.uses])
  | zero => rfl
  | succ a ih =>
    exact congrArg E.succ (ih (fun i hi => agree i hi))
  | add a b ih jh =>
    simp only [num]
    rw [ih (fun i hi => agree i (by simp [StockScopedNumber.uses,hi])),
      jh (fun i hi => agree i (by simp [StockScopedNumber.uses,hi]))]
  | mul a b ih jh =>
    simp only [num]
    rw [ih (fun i hi => agree i (by simp [StockScopedNumber.uses,hi])),
      jh (fun i hi => agree i (by simp [StockScopedNumber.uses,hi]))]

theorem numPlanValue (ν : Names) (c : Ctx) (t : NumTm) (wt : t.wf c = true) :
    (numPlan ν c t).value = num ν t :=
  numCongr t (fun i hi => numPlanDecode ν c t (usedInScope c t wt i hi))

theorem selfBase {ν : Names} {c : Ctx} {t : NumTm} {C : Br}
    (wf : t.wf c = true) (hg : GroundNames ν) (hk : 1 < c.length)
    (rows : ∀ i ∈ StockScopedNumber.uses t, C[i]? = some (pos (.number (ν .nat i)))) :
    Base c.length (numPlan ν c t) C := by
  intro i hi
  have idx := usedInScope c t wf i hi
  have eq := numPlanDecode ν c t idx
  have x := natOK hg hk i
  have x' : OK c.length [] ((numPlan ν c t).decode .nat i) (.obj 0) := by rwa [eq]
  refine ⟨⟨ν .nat i,i,.refl (ν .nat i)⟩,?_,rows i hi,?_,?_,x,x'⟩
  · simpa only [numPlan,Nat.zero_add] using layoutAt ν c 0 i idx
  · exact x.check |> decide_eq_true
  · simp [Line.ends,eq]

theorem knownSome {R : Root} {path : Site} (s : Sealed R path) (t : NumTm)
    (rule : s.request.rule = .eqRefl .nat (.num t))
    (hk : 1 < s.request.context.length)
    (wf : t.wf s.request.context = true)
    (hb : well s.request.context.length s.request.target = true)
    (rows : ∀ i ∈ StockScopedNumber.uses t,
      s.request.target[i]? = some (pos (.number (nominal s.request.scope .nat i))))
    (slot : ∃ ix, StockTheoryRelationAdapters.physical s.request (.right 0)
      (neg (.equality .nat (num (nominal s.request.scope) t) (num (nominal s.request.scope) t))) = some ix) :
    ∃ p, p.audit s.request.context.length s.request.target = true ∧
      StockAllTheoryDirect.knownTheory s.request = some ⟨s.request,StockLogicalBase.embed p⟩ := by
  let r := s.request
  let ν := nominal r.scope
  let x := num ν t
  let p := numPlan ν r.context t
  let P : NatPair := ⟨r.target,p,p,.refl x⟩
  have vp : p.value = x := numPlanValue ν r.context t wf
  have bs : Base r.context.length p r.target := selfBase wf (nominalGround r.scope) hk rows
  obtain ⟨i,physical⟩ := slot
  have row : neg (.equality .nat x x) ∈ r.target := by
    unfold StockTheoryRelationAdapters.physical at physical
    cases eq : r.ports.find? (fun x => decide (x.coordinate = .right 0)) with
    | none => simp [r,eq] at physical
    | some item =>
      by_cases hit : item.row = neg (.equality .nat x x) ∧
          r.target[item.index]? = some (neg (.equality .nat x x))
      · exact memAt hit.2
      · simp [r,ν,x,eq,hit] at physical
  have pl : P.line.check r.context.length P.roof = true := by
    have ty : OK r.context.length [] x (.obj 0) :=
      numTyped (Nat.zero_lt_of_lt hk) t
        (fun i _ => natOK (nominalGround r.scope) hk i)
    change (Line.refl x).check r.context.length r.target = true
    exact decide_eq_true ty.check
  have pe : P.line.ends = (P.l.value,P.r.value) := by
    change (x,x) = (p.value,p.value)
    rw [vp]
  have goalPort : neg (.equality .nat P.l.value P.r.value) ∈ P.roof := by
    change neg (.equality .nat p.value p.value) ∈ r.target
    simpa only [vp] using row
  obtain ⟨out,exactSolve,checked⟩ := solveSome _ P hk hb goalPort pl pe bs bs
  refine ⟨out,checked,?_⟩
  simp [StockAllTheoryDirect.knownTheory,rule,StockTheoryNatCovKits.knownTheory,
    StockTheoryNatCovKits.knownNatRefl,hk,physical]
  change (NatPair.solve s.request.context.length P).bind
    (fun t => some (Reply.mk s.request (StockLogicalBase.embed t))) =
      some (Reply.mk s.request (StockLogicalBase.embed out))
  rw [exactSolve]
  rfl

end StockKnownNatReflTotal
