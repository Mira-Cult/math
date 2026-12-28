import GradedClocks.Internal.ApertureTierOracle
import GradedClocks.Internal.ApertureTierMeter
import GradedClocks.Internal.ApertureTierFailure

/-! From a correct numerical witness to an independently defined graded
clock. Source.tree and the evaluation proof are used only in proofs, not
by lower, width or the emitted program. No order hypothesis is imposed
on e unless calibrating an externally supplied Descent.Order. -/
namespace Aperture.Tier.Native.Ask
open Aperture.Pure.Online (Library Test)
open Aperture.Pure.Oracle (Run initial)
open Aperture.Descent (Order descent Stream reads)
open Factor (program used)
variable {e : Test} {g : Nat} (L : Library e) (w : Source g)

/-- This is the source-side proof obligation. It does not include totality. -/
def Correct (e : Test) (w : Source g) :=
  ∀ (r : Stream) n, Run r (.run w.term initial) (.num n) → e (r (n+1)) (r n) ≠ 1

theorem first (h : Correct e w) : Failure.Exact e (Cache.reader e w.tree []) := by
  intro r
  obtain ⟨i,ok,bad,len⟩ := Cache.firstInvalid e r w.tree
    (h r _ (w.runOn r))
  exact ⟨i,⟨ok,bad⟩,len⟩

theorem wellFounded (h : Correct e w) : WellFounded (fun y x => e y x = 1) :=
  (first w h).wellFounded

def lower := typedSeed (w.readerTyped L)
def width := guardFor (lower L w).proof

def emitted := program (lower L w).proof

/-- An alternative way to calculate the exact width and greatest
specialization in the generated typing without constructing the CPS
derivation. This still includes the online CBV typing and fixed library. -/
def index := (Meter.finalScore true (w.readerTyped L), Meter.width (w.readerTyped L))

theorem indexEq : (used (lower L w).proof, width L w) = index L w :=
  Prod.ext (Meter.colourEq (w.readerTyped L)) (Meter.widthEq (w.readerTyped L))

theorem fits {d} (le : width L w ≤ d) : (emitted L w).width ≤ d := admits _ le

noncomputable def outcome {d} (le : width L w ≤ d) (full : Bool) :=
  Graded.Raw.runTree (emitted L w) (fits L w le) full

theorem reader {d} (le : width L w ≤ d) :
    outcome L w le false = Cache.reader e w.tree [] := by
  have b := budget (w.readerTyped L) le
  exact ((b.2.2.1 _).mp (w.readerRuns L)).symm

theorem funded {d} (le : width L w ≤ d) (h : Correct e w) :
    let go := Graded.Raw.annotate (emitted L w) (fits L w le)
    Graded.Clean (Graded.Raw.rules go) Graded.start ∧
      Failure.Exact e (outcome L w le false) ∧
      Tree.Below (outcome L w le false) (Graded.cap (max 1 g) d false) ∧
      Tree.Below (outcome L w le true) (Graded.cap (max 1 g) d true) := by
  have b := budget (w.readerTyped L) le
  exact ⟨b.1,by rw [reader]; exact first w h,b.2.2.2⟩

theorem metered (h : Correct e w) :
    let point := index L w
    let t := outcome L w (Nat.le_refl _) false
    Failure.Exact e t ∧ Tree.Below t (Graded.cap point.1 point.2 false) ∧
      Tree.Below (outcome L w (Nat.le_refl _) true) (Graded.cap point.1 point.2 true) := by
  rw [←indexEq]
  have firstFail := (funded L w (Nat.le_refl _) h).2.1
  have pay := bounded (lower L w).proof (Nat.le_refl _) (Nat.le_refl _)
  exact ⟨firstFail,pay.2.2.2⟩

theorem shared (H : Nat) (types : Scan.Tower.authored (lower L w).proof ≤ H) :
    width L w ≤ preGuard (max 1 g) H :=
  guardPre _ (lower L w).grade types

theorem orderTree {d} (le : width L w ≤ d) (h : Correct e w)
    (E : Order) (same : ∀ y x, e y x = 1 ↔ E.lt y x) :
    outcome L w le false = descent E := by
  apply Descent.firstTree
  intro r
  obtain ⟨n,⟨ok,bad⟩,len⟩ := (funded L w le h).2.1 r
  exact ⟨n,⟨fun i hi => (same _ _).mp (ok i hi),fun v => bad ((same _ _).mpr v)⟩,len⟩

theorem orderBudget (H : Nat) (types : Scan.Tower.authored (lower L w).proof ≤ H)
    (h : Correct e w) (E : Order) (same : ∀ y x, e y x = 1 ↔ E.lt y x) :
    Tree.Below (descent E) (Graded.cap (max 1 g) (preGuard (max 1 g) H) false) := by
  have le := shared L w H types
  rw [←orderTree L w le h E same]
  exact (funded L w le h).2.2.1

/-- The source may report any failed edge. The emitted program stops
at the *first* failed edge, so no assumption of prompt-minimal source
code or of freshness of its addressed queries is needed. -/
theorem firstDelivery {d} (le : width L w ≤ d) (h : Correct e w) (r : Stream) :
    let k := used (lower L w).proof
    let body := Graded.Raw.annotate (emitted L w) (fits L w le)
    ∃ (i : Nat) (x : Graded.Raw.Value k d) (es xs : List Event),
      Failure.Bad e r i ∧ reads (outcome L w le false) r = i + 2 ∧
      Graded.Trace (Graded.Raw.rules body) Graded.Raw.sourceLabel Graded.start es (.run x []) ∧
      Graded.Delivered d x ∧
      Graded.Trace (Graded.clock (max 1 g) d) Graded.clockLabel Graded.start xs
        (.run (Graded.Raw.erase x) []) ∧
      Graded.Delivered d (Graded.Raw.erase x) ∧
      xs.map Event.external = es ∧ xs.length = es.length ∧
      es.flatMap Event.answers = Graded.prefixOf (i+2) r ∧
      xs.flatMap Event.answers = Graded.prefixOf (i+2) r := by
  obtain ⟨i,bad,count⟩ := (funded L w le h).2.1 r
  obtain ⟨_,x,es,xs,raw,del,clk,endMark,ev,len,p,q⟩ := delivery (w.readerTyped L) le r
  have z := congrArg (fun n => Graded.prefixOf n r) count
  exact ⟨i,x,es,xs,bad,count,raw,del,clk,endMark,ev,len,p.trans z,q.trans z⟩

end Aperture.Tier.Native.Ask
