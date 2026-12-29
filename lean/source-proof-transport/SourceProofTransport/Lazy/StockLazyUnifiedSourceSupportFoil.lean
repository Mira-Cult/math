import SourceProofTransport.Lazy.StockLazyUnifiedNominalSupport

set_option warningAsError true
namespace StockLazyUnifiedFront.ScopeCredit.SourceSupportFoil
open Z3Source RichGentzen RichGentzen.Signed RichGentzen.Internal StockIndexedCutTree
open StockTheoryLeafEnvelope (Root Sealed Reply)
open StockCompSourceEntrance (w)
open ScopedSem (Algebra eval visible proj)

def ctx : Ctx := [0,0]
def a0 : Fm := .bot
def a1 : Fm := .eqN .zero .zero
def actual : Pf := .andR (.comp .nat a0) (.comp .nat a1)
def root : Root := ⟨ctx,actual⟩
def goal : Seq := ⟨[],[.and (compFormula .nat a0) (compFormula .nat a1)]⟩

theorem authored : infer ctx actual = some goal := by decide +kernel

def selectedRule (path : Site) : Option StockTheoryLeafEnvelope.Rule :=
  (StockTheoryLeafEnvelope.«seal» root path).map fun s => s.request.rule

theorem two_selected :
    selectedRule [0] = some (.comp .nat a0) ∧ selectedRule [1] = some (.comp .nat a1) := by
  decide +kernel

theorem both_original_packs :
    ∃ (L : Sealed root [0]) (T : Sealed root [1]) (left right : Tree),
      StockTheoryLeafEnvelope.«seal» root [0] = some L ∧
      StockTheoryLeafEnvelope.«seal» root [1] = some T ∧
      L.request.rule = .comp .nat a0 ∧ T.request.rule = .comp .nat a1 ∧
      (StockCompLiteralJoin.pack L.request .nat a0 left).audit L.request.context.length L.request.target = true ∧
      (StockCompLiteralJoin.pack T.request .nat a1 right).audit T.request.context.length T.request.target = true ∧
      StockTheoryLeafEnvelope.construct L StockAllTheoryReadyUnified.policy =
        some ⟨L.request,StockLogicalBase.embed (StockCompLiteralJoin.pack L.request .nat a0 left)⟩ ∧
      StockTheoryLeafEnvelope.construct T StockAllTheoryReadyUnified.policy =
        some ⟨T.request,StockLogicalBase.embed (StockCompLiteralJoin.pack T.request .nat a1 right)⟩ := by
  have h := two_selected
  unfold selectedRule at h
  cases l : StockTheoryLeafEnvelope.«seal» root [0] with
  | none => simp [l] at h
  | some L =>
    cases t : StockTheoryLeafEnvelope.«seal» root [1] with
    | none => simp [t] at h
    | some T =>
      have ll : L.request.rule = .comp .nat a0 := Option.some.inj (by simpa only [l,Option.map] using h.1)
      have rr : T.request.rule = .comp .nat a1 := Option.some.inj (by simpa only [t,Option.map] using h.2)
      obtain ⟨left,la,lk⟩ := StockChosenCompPack.selected L .nat a0 ll
      obtain ⟨right,ra,rk⟩ := StockChosenCompPack.selected T .nat a1 rr
      exact ⟨L,T,left,right,rfl,rfl,ll,rr,la,ra,lk,rk⟩

/-- An intentional small semantic observation model, not the CoreTests
proof pole. Number and Good guards in this model are true, so the
observer distinguishes the two actual canonical payload functions. -/
def observer : Algebra Bool := ⟨false,fun _ _ => true,(fun b => !b),(fun a b => a && b),
  fun _ _ => true,fun _ _ => false⟩

def actualObject (r : StockTheoryLeafEnvelope.Request) (a : Fm) : ScopedSem.D Bool 1 :=
  proj observer 1 (eval observer (ScopedSem.free observer) ScopedSem.padding (w r .nat a)).1

def observerTerm : E := .ap (.p 1 0) .zero

theorem selected_payloads_not_exchangeable (L : Sealed root [0]) (T : Sealed root [1]) :
    let ρ := ScopedSem.free observer
    let σ := ScopedSem.padding
    let d := actualObject L.request a0
    let e := actualObject T.request a1
    OK 2 [] observerTerm .fm ∧
      (eval observer (scopedOverride ρ 1 0 d) σ observerTerm).2 = false ∧
      (eval observer (scopedOverride ρ 1 0 e) σ observerTerm).2 = true ∧
      d ≠ e := by
  refine ⟨OK.ofCheck (by decide),rfl,rfl,?_⟩
  intro equal
  have impossible := congrArg (fun d : ScopedSem.D Bool 1 => d.2 .zero) equal
  change false = true at impossible
  cases impossible

/-- Genuine ordered Stock source and actual selected guarded proof
values, both at the same root. Their simultaneous live dynamic
installation is not asserted by this theorem. -/
theorem source_generated_capture_foil :
    ∃ (L : Sealed root [0]) (T : Sealed root [1]) (left right : Tree),
      StockTheoryLeafEnvelope.construct L StockAllTheoryReadyUnified.policy =
        some ⟨L.request,StockLogicalBase.embed (StockCompLiteralJoin.pack L.request .nat a0 left)⟩ ∧
      StockTheoryLeafEnvelope.construct T StockAllTheoryReadyUnified.policy =
        some ⟨T.request,StockLogicalBase.embed (StockCompLiteralJoin.pack T.request .nat a1 right)⟩ ∧
      (eval observer (scopedOverride (ScopedSem.free observer) 1 0 (actualObject L.request a0))
        ScopedSem.padding observerTerm).2 = false ∧
      (eval observer (scopedOverride (ScopedSem.free observer) 1 0 (actualObject T.request a1))
        ScopedSem.padding observerTerm).2 = true := by
  obtain ⟨L,T,left,right,_,_,_,_,_,_,LL,TT⟩ := both_original_packs
  obtain ⟨_,f,t,_⟩ := selected_payloads_not_exchangeable L T
  exact ⟨L,T,left,right,LL,TT,f,t⟩

#print axioms authored
#print axioms source_generated_capture_foil
end StockLazyUnifiedFront.ScopeCredit.SourceSupportFoil

