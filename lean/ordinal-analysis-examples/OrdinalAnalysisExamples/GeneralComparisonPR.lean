import OrdinalAnalysisExamples.RelativePrimitive
import OrdinalAnalysisExamples.GeneralComparison
import OrdinalAnalysisExamples.ComparisonPR

/-! Actual numerical realizations of the three conversions in Article 1,
Proposition 3.2. The same finite closure works at every oracle degree. -/
set_option autoImplicit false
set_option warningAsError true
namespace OrdinalProperties.RelativeSearch
open General
open Encodable

def historyDecode (k : Nat) : List Nat := (decode k).getD []
@[simp] theorem historyRoundTrip (p : List Nat) : historyDecode (encode p) = p := by
  simp [historyDecode]

theorem historyDecodePR : Primrec historyDecode :=
  Primrec.option_getD.comp Primrec.decode (Primrec.const [])

theorem rawSingletonPR : Primrec (fun n : Nat => encode [n]) :=
  Primrec.encode.comp (Primrec.list_cons.comp Primrec.id (Primrec.const []))

theorem firstPR : Primrec General.first := by
  apply Primrec.of_eq (Primrec.list_rec Primrec.id (Primrec.const 0)
    (show Primrec₂ (fun (_ : List Nat) (p : Nat × List Nat × Nat) =>
      if p.2.1 = [] then p.1 else p.2.2) from
      Primrec.ite (Primrec.eq.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)) (Primrec.const []))
        (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
  intro p
  induction p with
  | nil => rfl
  | cons a p ih => simp [General.first, ← ih]

theorem depthPR : Primrec General.depth :=
  Primrec.nat_sub.comp Primrec.list_length (Primrec.const 1)

def rawRoute (p b : Nat) : Nat :=
  if historyDecode p = [] then 0 else
  if depth (historyDecode p) = 0 then 3*b+1
  else 3*Nat.pair b (Nat.pair b (depth (historyDecode p)-1))+2

theorem rawRoutePR : Primrec₂ rawRoute := by
  unfold Primrec₂ rawRoute
  let dec := historyDecodePR.comp (Primrec.fst : Primrec (Prod.fst : Nat × Nat → Nat))
  let d := depthPR.comp dec
  let b : Primrec (Prod.snd : Nat × Nat → Nat) := Primrec.snd
  let mul3 {f : Nat × Nat → Nat} (hf : Primrec f) :=
    Primrec.nat_mul.comp (Primrec.const 3) hf
  exact Primrec.ite (Primrec.eq.comp dec (Primrec.const []))
    (Primrec.const 0)
    (Primrec.ite (Primrec.eq.comp d (Primrec.const 0))
      (Primrec.succ.comp (mul3 b))
      (Primrec.nat_add.comp (mul3 (Primrec₂.natPair.comp b
        (Primrec₂.natPair.comp b (Primrec.nat_sub.comp d (Primrec.const 1))))) (Primrec.const 2)))

variable {S : Tree}
theorem rawRouteExact (p : Nat) (b : FirstBound S) :
    rawRoute p (b.value (first (historyDecode p))) =
      nodeCode (b.compare.send (historyDecode p)) := by
  unfold rawRoute FirstBound.compare
  dsimp
  by_cases h : historyDecode p = [] <;> simp [h,nodeCode]
  cases depth (historyDecode p) <;> simp [route]

def rawQLabel (k : Nat) : Nat :=
  if k % 3 = 0 then 0 else if k % 3 = 1 then nodeFirst k+1
  else work empty (nodeFirst k) (nodeSecond k) - nodeThird k

theorem rawQLabelPR : Primrec rawQLabel := by
  unfold rawQLabel
  let tag := Primrec.nat_mod.comp Primrec.id (Primrec.const 3)
  exact Primrec.ite (Primrec.eq.comp tag (Primrec.const 0)) (Primrec.const 0)
    (Primrec.ite (Primrec.eq.comp tag (Primrec.const 1)) (Primrec.succ.comp nodeFirstPR)
      (Primrec.nat_sub.comp ((workPR (show Primrec₂ empty from Primrec.const false)).comp nodeFirstPR nodeSecondPR) nodeThirdPR))

theorem rawQLabelExact (n : Node) :
    rawQLabel (nodeCode n) = boundQ.labelling.label n := by
  cases n with
  | root => rfl
  | first n => simp [rawQLabel,firstTag,firstNode,Bound.labelling,boundQ]
  | tail n t j =>
    have h := tailNode n t j
    simp [rawQLabel,tailTag,h.1,h.2.1,h.2.2,Bound.labelling]

variable {O : Set (Nat → Nat)}

theorem firstBoundComparisonPR (b : FirstBound S) (h : PrimrecIn O b.value) :
    PrimrecIn O (fun p => nodeCode (b.compare.send (historyDecode p))) :=
  PrimrecIn.ofEq
    (PrimrecIn.binary rawRoutePR (.prim Primrec.id) (.comp h (.prim (firstPR.comp historyDecodePR))))
    (fun p => rawRouteExact p b)

theorem firstBoundLabelPR (b : FirstBound S) (h : PrimrecIn O b.value) :
    PrimrecIn O (fun p => b.label.value (historyDecode p)) :=
  PrimrecIn.binary Primrec.nat_sub (.comp h (.prim (firstPR.comp historyDecodePR)))
    (.prim (depthPR.comp historyDecodePR))

theorem omegaLabelBoundPR (m : OmegaLabel S)
    (h : PrimrecIn O (fun p => m.value (historyDecode p))) :
    PrimrecIn O m.bound.value :=
  PrimrecIn.ofEq (.comp h (.prim rawSingletonPR)) (fun n => by change m.value (historyDecode (encode [n])) = m.value [n]; rw [historyRoundTrip])

theorem comparisonLabelPR (f : IntoQ S)
    (h : PrimrecIn O (fun p => nodeCode (f.send (historyDecode p)))) :
    PrimrecIn O (fun p => f.label.value (historyDecode p)) :=
  PrimrecIn.ofEq (.comp (.prim rawQLabelPR) h) (fun _p => rawQLabelExact _)

/-- Exact equivalence of admitted witnesses with numerical oracle-PR maps,
on the fixed total history decoder, not just on legal paths. -/
theorem relativeConversions :
    (∃ f : IntoQ S, PrimrecIn O (fun p => nodeCode (f.send (historyDecode p)))) ↔
      ∃ b : FirstBound S, PrimrecIn O b.value := by
  constructor
  · rintro ⟨f,h⟩
    exact ⟨f.label.bound, omegaLabelBoundPR _ (comparisonLabelPR f h)⟩
  · rintro ⟨b,h⟩
    exact ⟨b.compare,firstBoundComparisonPR b h⟩

theorem relativeLabelConversions :
    (∃ b : FirstBound S, PrimrecIn O b.value) ↔
      ∃ m : OmegaLabel S, PrimrecIn O (fun p => m.value (historyDecode p)) := by
  constructor
  · rintro ⟨b,h⟩
    exact ⟨b.label,firstBoundLabelPR b h⟩
  · rintro ⟨m,h⟩
    exact ⟨m.bound,omegaLabelBoundPR m h⟩

#print axioms relativeConversions
#print axioms relativeLabelConversions
end OrdinalProperties.RelativeSearch
