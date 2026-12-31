import OrdinalAnalysisAdaptersBuchholzMathlib436.ClassicalAnchorCarrier
import OrdinalAnalysisAdaptersBuchholzMathlib436.OrdinaryLeastCollapse
set_option autoImplicit false
namespace OrdinalAnalysis.ClassicalAnchors
open Ordinal Set ClassicalPolynomial HereditaryGoodstein
open scoped Ordinal
open OrdinaryLeastCollapse
noncomputable section

def leastInput : Input ALabel oneType :=
  ⟨A4Label.before,aLabelWF,A4Label.support,C.theta,C.support_lt,C.comparison⟩
def leastC : A4Collapse oneType :=
  ⟨leastInput.leastTheta,leastInput.leastSupport,leastInput.leastCompare⟩

def semanticMarker (n : Nat) : ALabel :=
  if n=1 then .poly .mω else if n=2 then .poly .mε else .sep

theorem markerEmpty (n : Nat) : (semanticMarker n).support=[] := by
  by_cases h : n=1 <;> by_cases h' : n=2 <;> simp [semanticMarker,h,h',A4Label.support,RawLabel.support]

theorem markerPrefix (n : Nat) (hn : 1≤n) (hn' : n≤3) (a : ALabel) :
    a.before (semanticMarker n) ↔
      ∃ l : Label n AO, a=.poly l.val := by
  have h:n=1 ∨ n=2 ∨ n=3:=by omega
  rcases h with rfl|rfl|rfl
  all_goals
    cases a <;> simp [semanticMarker,A4Label.before]
  case inl.poly l=>cases l <;> simp [RawLabel.before,RawLabel.tag,RawLabel.stage]
  case inr.inl.poly l=>cases l <;> simp [RawLabel.before,RawLabel.tag,RawLabel.stage]
  case inr.inr.poly l=>cases l <;> simp [RawLabel.stage]

def widen {β : Ordinal.{0}} (h : β<oneType) (x : Set.Iio β) : AO :=
  ⟨x.val,(show x.val<β from x.property).trans h⟩
def pushPoly {β : Ordinal.{0}} {n : Nat} (h : β<oneType) (l : Label n (Set.Iio β)) : ALabel :=
  .poly (l.val.map (widen h))
theorem pushPolySupport {β : Ordinal.{0}} {n : Nat} (h : β<oneType) (l : Label n (Set.Iio β)) :
    (pushPoly h l).support=l.val.support.map (widen h) :=
  ClassicalPolynomial.mapSupport _ _
theorem pushPolyBefore {β : Ordinal.{0}} {n : Nat} (h : β<oneType) {l m : Label n (Set.Iio β)}
    (e : l.val.before (fun x y=>x.val<y.val) m.val) : (pushPoly h l).before (pushPoly h m) :=
  mapBefore (widen h) (fun _ _ h=>h) e
theorem pushPolyPrefix {β : Ordinal.{0}} {n : Nat} (hn : 1≤n) (hn' : n≤3)
    (h : β<oneType) (l : Label n (Set.Iio β)) :
    (pushPoly h l).before (semanticMarker n) :=
  (markerPrefix n hn hn' _).mpr ⟨⟨l.val.map (widen h),by rw [mapStage];exact l.property⟩,rfl⟩
def markerValue (A : A4Collapse oneType) (n : Nat) : Ordinal.{0} :=
  (A.theta (semanticMarker n)).val
theorem markerValueBelow (A : A4Collapse oneType) (n : Nat) :
    markerValue A n<oneType := (A.theta (semanticMarker n)).property

theorem belowMarker (A : A4Collapse oneType) {n : Nat} (hn : 1≤n) (hn' : n≤3)
    (l : Label n (Set.Iio (markerValue A n))) :
    (A.theta (pushPoly (markerValueBelow A n) l)).val<markerValue A n := by
  apply A.comparison _ (semanticMarker n) (pushPolyPrefix hn hn' _ l)
  intro x hx
  rw [pushPolySupport] at hx
  obtain ⟨y,hy,rfl⟩:=List.mem_map.mp hx
  exact y.property

def prefixCollapse (A : A4Collapse oneType) (n : Nat) (hn : 1≤n) (hn' : n≤3) :
    Collapse n (markerValue A n) where
  theta l:=⟨(A.theta (pushPoly (markerValueBelow A n) l)).val,belowMarker A hn hn' l⟩
  support_lt l x hx:=A.support_lt (pushPoly (markerValueBelow A n) l) (widen (markerValueBelow A n) x) (by rw [pushPolySupport];exact List.mem_map_of_mem hx)
  comparison l m h hs:=by
    apply A.comparison (pushPoly (markerValueBelow A n) l) (pushPoly (markerValueBelow A n) m)
      (pushPolyBefore _ h)
    intro x hx
    rw [pushPolySupport] at hx
    obtain ⟨y,hy,rfl⟩:=List.mem_map.mp hx
    exact hs y hy

theorem markerOmegaLower (A : A4Collapse oneType) : omegaPower≤markerValue A 1 :=
  a1Least.2 _ ⟨prefixCollapse A 1 (by decide) (by decide)⟩
theorem markerEpsilonLower (A : A4Collapse oneType) : ε₀≤markerValue A 2 :=
  a2Least.2 _ ⟨prefixCollapse A 2 (by decide) (by decide)⟩
theorem markerGammaLower (A : A4Collapse oneType) : Γ₀≤markerValue A 3 :=
  a3Least.2 _ ⟨prefixCollapse A 3 (by decide) (by decide)⟩

#print axioms prefixCollapse
end
end OrdinalAnalysis.ClassicalAnchors
