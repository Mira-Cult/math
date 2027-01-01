import OrdinalAnalysisAdaptersTransfer436.ReplayMarks
import OrdinalAnalysisAdaptersTransfer436.ReaderFragment
import OrdinalAnalysisAdaptersTransfer436.CollapseTransfer
import OrdinalAnalysisAdaptersTransfer436.MarkerRestrictions

/-!
Search terms · physical Laver chart | diagonal schedule | query reply |
Stock WO | launch header | collapse marker | static width | local source-step inclusion

Read the ask from the physical stack, then check the child independently
in the fair chart. The chart checks the entire path including the grade
and width selectors. At Stock launch we recover the emitted guard width
from that address and from the clock-native marker. These statements
do not place a reader execution inside a physical clock.
-/
set_option autoImplicit false
namespace OrdinalAnalysisAdapters436.MarkerLaunch
open OrdinalAnalysis OrdinalAnalysis.Operational
open Aperture.MarkerAddress Aperture.MarkerAddress.Graph
open Aperture.KB (Word pack unpack unpack_pack)
open StockSponsor.Graph (Port index_word)
open GraphReplay

variable (g d : Nat)

/-- Check the actual parent address and append the diagonal zero receipt. -/
def extend (h : Word) (n : Nat) :=
  check interface 0 (decodePath (name g d h) ++ [(repeatIndex n,0)])

theorem extended {h : Word} (p : Port g d h) (n : Nat) :
    extend g d h n = some (pack (g :: d :: (h ++ [n]))) := by
  have legal := StockSponsor.Graph.live (p.advance n)
  rw [StockSponsor.Graph.Legal,index_word] at legal
  unfold extend name liftCode
  rw [index_word,pathRoundtrip]
  exact (directStep _ (g :: d :: h) n
    (liftedCheck _ (validPrefix _ _ [n] legal)) legal).1

def chartTarget : Target sig := { target g d with
  legalReply := fun h port n =>
    port = h ∧ Nonempty (Port g d h) ∧ (extend g d h n).isSome }

/-- Select only a physically enabled label. For answers, recover the new
history from the checked chart state, removing the two fixed selectors. -/
def chartUpdate (h : Word) (l : Label sig) : Option Word :=
  (update g d h l).bind fun y =>
    match l with
    | .quiet _ => some y
    | .answer _ n => (extend g d h n).map fun u => (unpack u).drop 2

def chartMachine : Machine sig := { machine g d with update := chartUpdate g d }

theorem chartUpdate_exact (h : Word) (l : Label sig) :
    chartUpdate g d h l = update g d h l := by
  unfold chartUpdate
  cases e : update g d h l with
  | none => rfl
  | some y =>
    cases l with
    | quiet _ => rfl
    | answer port n =>
      obtain ⟨rfl,⟨p⟩⟩ := isReply g d (validUpdate g d e)
      rw [(next g d (answer g d p n)).1] at e
      cases e
      simp [extended g d p n,unpack_pack]

theorem chartReply :
    Capability.Reduction.LimitReplyLegal (chartTarget g d) (chartMachine g d) (limit g d) := by
  rintro _ _ _ n _ ⟨rfl,⟨p⟩⟩ _
  exact ⟨rfl,⟨p⟩,Option.isSome_iff_exists.mpr ⟨_,extended g d p n⟩⟩

theorem chartChild :
    Capability.Reduction.LimitChildRealized (chartTarget g d) (chartMachine g d)
      (limit g d) child := by
  intro job h port n i w l
  exact (chartUpdate_exact g d h (.answer port n)).trans (limitChild g d job h port n i w l)

/-- The added receipt check does not change the legal-reply domain. -/
theorem sameDomain (h a : Word) (n : Nat) :
    (chartTarget g d).legalReply h a n ↔ (target g d).legalReply h a n := by
  constructor
  · exact fun e => ⟨e.1,e.2.1⟩
  · rintro ⟨rfl,⟨p⟩⟩
    exact ⟨rfl,⟨p⟩,Option.isSome_iff_exists.mpr ⟨_,extended g d p n⟩⟩

open StockSponsor.Graph (gateWord)

/-- A nonempty live family at every grade and positive width. -/
theorem gateAnswers (n : Nat) :
    (chartTarget g (d+1)).legalReply gateWord gateWord n ∧
    (chartMachine g (d+1)).update gateWord (.answer gateWord n) =
      some (gateWord ++ [n]) := by
  obtain ⟨i,w,l⟩ := liveLimit g d
  exact ⟨chartReply g (d+1) [] gateWord gateWord n i w l,
    chartChild g (d+1) [] gateWord gateWord n i w l⟩

open FiniteTrace.ClockNative

def chartHeader (a : Nat) : Option (Nat × Nat) :=
  (check interface 0 (decodePath a)).bind fun u =>
    match unpack u with
    | i :: j :: _ => some (i,j)
    | _ => none

def collapseHeader : StagedBH.Term Trace → Option (Nat × Nat)
  | .psi _ (.history i j _) _ => some (i,j)
  | _ => none

theorem chartHeader_exact {h : Word} (v : GraphReplay.valid g d h) :
    chartHeader (name g d h) = some (g,d) := by
  have legal := (StockSponsor.Graph.index_legal g d h).mpr v
  rw [StockSponsor.Graph.Legal,index_word] at legal
  unfold chartHeader name liftCode
  rw [index_word,pathRoundtrip,liftedCheck _ legal]
  simp [unpack_pack]

theorem launch (b : StockReader.Image) :
    chart.legal (name b.grade b.width []) ∧
    chartHeader (name b.grade b.width []) = some (b.grade,b.width) ∧
    (fixedMarkerOrder b.grade b.width).legal (mark b.grade b.width []) ∧
    collapseHeader (mark b.grade b.width []) = some (b.grade,b.width) :=
  ⟨chartLegal _ _ [] rfl, chartHeader_exact _ _ (h := []) rfl, collapseLegal _ _ [] rfl, rfl⟩

open StockReader
open Aperture.Tier.Source.Target (read?)

def resource (s : Source) := ((read? s.1 s.2.1 s.2.2).map cost).getD 0
def bound (r : Nat) := 3 * (8*r+35) + 6

theorem chartWidth : Capability.Resource.StaticWidth admitted resource
    (fun s => (((compile s).bind fun b => chartHeader (name b.grade b.width [])).map Prod.snd).getD 0)
    bound := by
  constructor
  intro s hs
  obtain ⟨b,e⟩ := Option.isSome_iff_exists.mp ((domain s).mpr hs)
  have t := staticWidth.upper s hs
  rw [e] at t ⊢
  simp only [Option.bind_some, (launch b).2.1]
  exact t

theorem collapseWidth : Capability.Resource.StaticWidth admitted resource
    (fun s => (((compile s).bind fun b => collapseHeader (mark b.grade b.width [])).map Prod.snd).getD 0)
    bound := by
  constructor
  intro s hs
  obtain ⟨b,e⟩ := Option.isSome_iff_exists.mp ((domain s).mpr hs)
  have t := staticWidth.upper s hs
  rw [e] at t ⊢
  exact t

/-! ## Local inclusion after the launch instruction

The width index is the compiler's actual guard budget. The first physical
digit records the emitted body's allowance. For each further instruction
the premise specifies a reachable raw state, a matching *current* physical
view and the raw control choice.
It does not assume the next view is legal or include a family edge.
This local law does not construct a global placement of a reader tree.
-/
namespace Families
open Aperture.Graded
open Capability.Reduction
open OrdinalAnalysisAdapters.CollapseTransfer (histories)

abbrev Job := Source × Image
def issued (g : Nat) (q : Job) : Prop := compile q.1 = some q.2 ∧ q.2.grade = g
def width (q : Job) := q.2.width
def first (q : Job) : Word := [q.2.body.n]

theorem issued_iff (s : Source) : admitted s ↔ ∃ b, issued b.grade (s,b) := by
  rw [← domain,Option.isSome_iff_exists]
  exact ⟨fun ⟨b,e⟩ => ⟨b,e,rfl⟩,fun ⟨b,e⟩ => ⟨b,e.1⟩⟩

theorem issuedWidth : Capability.Resource.StaticWidth (issued g)
    (fun q => resource q.1) width bound := by
  constructor
  intro q h
  have t := staticWidth.upper q.1 ((issued_iff q.1).mpr ⟨q.2,h.1,rfl⟩)
  rw [h.1] at t
  exact t

/-- Independently given local instruction, including private operations. -/
def instruction (b : Image) (h : Word) (a : Nat) : Prop :=
  ∃ (x : Raw.Value b.grade b.width) (op : Raw.Instr b.grade b.width), ∃ k n,
    (∃ es, Aperture.Graded.Trace (Raw.rules b.body) Raw.sourceLabel start es (.run x (op :: k))) ∧
    GraphReplay.replay b.grade b.width h = some (Raw.project (.run x (op :: k))) ∧
    a = (Raw.control b.body op).getD n

theorem advances (b : Image) {h : Word} {a : Nat} (e : instruction b h a) :
    GraphReplay.valid b.grade b.width (h ++ [a]) := by
  obtain ⟨x,op,k,n,_,p,rfl⟩ := e
  apply Option.isSome_iff_exists.mpr
  refine ⟨Raw.project (Aperture.Graded.step (Raw.rules b.body) x k n op),?_⟩
  rw [GraphReplay.replay,StockSponsor.Graph.follow_append p,Raw.stepMap]
  rfl

theorem boot (q : Job) : instruction q.2 [] q.2.body.n :=
  ⟨.dot,.launch,[],0,⟨_,.nil _⟩,rfl,rfl⟩

/-- The very next instruction is the actual emitted body selection. -/
theorem build (q : Job) : instruction q.2 (first q) (Raw.bodyCode q.2.body 1) :=
  ⟨.dot,.build q.2.body [Aperture.Graded.wrap q.2.width .dot],[.observe],0,
    ⟨_,.cons (a := 0) (.nil _)⟩,rfl,rfl⟩

def moves {S : Type} (label : Image → Word → S) (q : Job) (t s : S) : Prop :=
  ∃ w a, first q <+: w ∧ instruction q.2 w a ∧ s = label q.2 w ∧ t = label q.2 (w ++ [a])

theorem nonempty {S : Type} (label : Image → Word → S) (q : Job) :
    ∃ t, moves label q t (label q.2 (first q)) :=
  ⟨_,_,_,List.prefix_refl _,build q,rfl,rfl⟩

def charts (g : Nat) : RuleFamily Nat Path where
  root j := (MarkerRestrictions.charts g).root (0,j)
  legal j := (MarkerRestrictions.charts g).legal (0,j)
  step j := (MarkerRestrictions.charts g).step (0,j)

def markers (g : Nat) : RuleFamily Nat (StagedBH.Term Trace) where
  root j := mark g j []
  legal j := (fixedMarkerOrder g j).legal
  step j t s := (fixedMarkerOrder g j).legal t ∧ ∃ a, readMarker t = readMarker s ++ [a]

def physical (_ : Image) (w : Word) := w
def address (b : Image) (w : Word) := liftWord (b.grade :: b.width :: w)
def term (b : Image) := mark b.grade b.width

private theorem recognized (b : Image) {w : Word} (v : GraphReplay.valid b.grade b.width w) :
    Aperture.KB.valid (Aperture.Graded.capOmega true) (b.grade :: b.width :: w) = true := by
  have h := (StockSponsor.Graph.index_legal b.grade b.width w).mpr v
  rw [StockSponsor.Graph.Legal,index_word] at h
  exact h

theorem clockLaunch :
    FamilyLaunchLegal (histories g) (issued g) width first := by
  rintro q ⟨_,rfl⟩
  exact (clockLanguage_exact _ _ _).mpr (recognized q.2 (advances q.2 (boot q)))

theorem clockSteps :
    FamilyIncludesSourceSteps (histories g) (issued g) width (moves physical) := by
  rintro q _ _ ⟨_,rfl⟩ _ ⟨w,a,_,e,rfl,rfl⟩
  exact ⟨(clockLanguage_exact _ _ _).mpr (recognized q.2 (advances q.2 e)),a,rfl⟩

theorem laverLaunch :
    FamilyLaunchLegal (charts g) (issued g) width (fun q => address q.2 (first q)) := by
  rintro q ⟨_,rfl⟩
  refine ⟨List.prefix_append (liftWord [q.2.grade,q.2.width]) (liftWord (first q)),?_⟩
  exact Option.isSome_iff_exists.mpr ⟨_,liftedCheck _ (recognized q.2 (advances q.2 (boot q)))⟩

theorem laverSteps :
    FamilyIncludesSourceSteps (charts g) (issued g) width (moves address) := by
  rintro q _ _ ⟨_,rfl⟩ _ ⟨w,a,_,e,rfl,rfl⟩
  have v := recognized q.2 (advances q.2 e)
  let p := q.2.grade :: q.2.width :: w
  refine ⟨(repeatIndex a,0),_,liftedCheck p (validPrefix _ p [a] v),receiptZero p a v,?_⟩
  simp [address,liftWord]

theorem collapseLaunch :
    FamilyLaunchLegal (markers g) (issued g) width (fun q => term q.2 (first q)) := by
  rintro q ⟨_,rfl⟩
  exact collapseLegal _ _ _ (advances q.2 (boot q))

theorem collapseSteps :
    FamilyIncludesSourceSteps (markers g) (issued g) width (moves term) := by
  rintro q _ _ ⟨_,rfl⟩ _ ⟨w,a,_,e,rfl,rfl⟩
  refine ⟨collapseLegal _ _ _ (advances q.2 e),a,?_⟩
  simp [term]

/-- The literal two-sort example remains in the launch domain at every
larger source ceiling. The grade here is the compiler's inferred grade. -/
theorem exampleIssued (k : Nat) :
    ∃ b, issued b.grade ((k+2,StockReader.Example.code,StockReader.Example.proof),b) :=
  (issued_iff _).mp (StockReader.Example.accepts k)

theorem clockReduction : ResourceReduction (histories g) (issued g)
    (fun q => resource q.1) width bound first (moves physical) :=
  ⟨issuedWidth g,clockLaunch g,clockSteps g⟩

theorem laverReduction : ResourceReduction (charts g) (issued g)
    (fun q => resource q.1) width bound (fun q => address q.2 (first q)) (moves address) :=
  ⟨issuedWidth g,laverLaunch g,laverSteps g⟩

theorem collapseReduction : ResourceReduction (markers g) (issued g)
    (fun q => resource q.1) width bound (fun q => term q.2 (first q)) (moves term) :=
  ⟨issuedWidth g,collapseLaunch g,collapseSteps g⟩

end Families
end OrdinalAnalysisAdapters436.MarkerLaunch
