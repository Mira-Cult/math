import FiniteOrderCollapsing.Lazy.CostHistory
set_option autoImplicit false
namespace FiniteTrace.LazyMajorant
open StructuralMajorant OrdinalAnalysis
universe u

/-- General digit-labelled branch comparison: the label alphabet may
contain fixed summand indices as well as variable-support families.
No injectivity or monotonicity of digit extraction is needed. -/
theorem labelledHistoryWF (A : RelationalOrder.{u}) (hA : WellFounded A.lt)
    (P : List Nat→Prop) (digit : A.Carrier→Nat)
    (closedPrefix : ∀ p w,P (p++w)→P p) (wf : WellFounded (DecoratedHistory.digitStep P)) :
    WellFounded ((RelationalOrder.historyLex A).suborder (fun w=>P (w.map digit))).lt := by
  let R (p : List Nat) (w v : List A.Carrier) := P (p++w.map digit) ∧ A.extensionLex w v
  have main : ∀ p w,P (p++w.map digit)→Acc (R p) w := by
    intro p
    induction p using wf.induction with
    | h p ih =>
      have all : ∀ u : A.Carrier,∀ w : List A.Carrier,
          P ((p++[digit u])++w.map digit)→Acc (R p) (u::w) := by
        intro u
        induction u using hA.induction with
        | h u smaller =>
          intro w hw
          have hp:=closedPrefix _ _ hw
          have ds : DecoratedHistory.digitStep P (p++[digit u]) p:=⟨hp,⟨_,rfl⟩⟩
          have acc:=ih _ ds w hw
          induction acc with
          | intro w _ sub =>
            constructor
            intro v hv
            cases v with
            | nil=>exact False.elim hv.2
            | cons a v =>
              have hv' : P ((p++[digit a])++v.map digit) := by
                simpa [List.append_assoc] using hv.1
              rcases hv.2 with h|⟨rfl,h⟩
              · exact smaller a h v hv'
              · exact sub v ⟨hv',h⟩ hv'
      intro w hw
      cases w with
      | nil =>
        constructor
        intro v hv
        cases v with
        | nil=>exact False.elim hv.2
        | cons u v=>exact all u v (by simpa [List.append_assoc] using hv.1)
      | cons u w=>exact all u w (by simpa [List.append_assoc] using hw)
  have aux (w : List A.Carrier) (h : Acc (R []) w) :
      ∀ hp : P (w.map digit), Acc ((RelationalOrder.historyLex A).suborder (fun w=>P (w.map digit))).lt ⟨w,hp⟩ := by
    induction h with
    | intro w _ ih =>
      intro hp
      constructor
      intro v hv
      exact ih v.val ⟨v.property,hv⟩ v.property
  exact ⟨fun w=>aux w.val (main [] w.val w.property) w.property⟩

/-- Exact alphabet of fixed indexes and variable-length increasing
lists, ordered first by constructor and then by the stated ordinary
length-first list comparison. -/
def costAlphabet (A : RelationalOrder.{u}) : RelationalOrder.{u} :=
  ((OrderFunctor.constant RelationalOrder.natural).binarySum OrderFunctor.increasingLists).obj A

theorem costAlphabetWF (A : RelationalOrder.{u}) (hA : WellFounded A.lt) :
    WellFounded (costAlphabet A).lt :=
  ((Capability.Operator.DilatorSpec.constant RelationalOrder.natural_wf).binarySum
    Capability.Operator.increasingListDilator).preserves.wf A hA

def digit {A : RelationalOrder.{u}} (x : (costAlphabet A).Carrier) : Nat :=
  match x with
  | ⟨⟨false⟩,i⟩=>i.down
  | ⟨⟨true⟩,l⟩=>l.val.length

def fixedTag (A : RelationalOrder.{u}) (i : Nat) : (costAlphabet A).Carrier := ⟨⟨false⟩,⟨i⟩⟩
def listTag (A : RelationalOrder.{u}) (l : DecoratedHistory.Alphabet A) : (costAlphabet A).Carrier := ⟨⟨true⟩,l⟩

/-- The exact decorated lazy leaf history: each edge uses its actual
receipt and its required kind of label, and the terminal receipt
passes the actual leaf test. -/
def positionFamily : CostD → Bool
  | .family _ _ => true
  | _ => false

inductive LeafPosition (A : RelationalOrder.{u}) : CostD→List (costAlphabet A).Carrier→Prop where
  | stop {c : CostD} {r : Receipt} : leaf c r=true→LeafPosition A c []
  | fixed {c d : CostD} {i : Nat} {r : Receipt} {w : List (costAlphabet A).Carrier} :
      positionFamily c=false→next c i r=some d→LeafPosition A d w→
      LeafPosition A c (fixedTag A i::w)
  | family {c d : CostD} {l : DecoratedHistory.Alphabet A} {r : Receipt} {w : List (costAlphabet A).Carrier} :
      positionFamily c=true→next c l.val.length r=some d→LeafPosition A d w→
      LeafPosition A c (listTag A l::w)

theorem LeafPosition.prefix {A : RelationalOrder.{u}} {d : CostD} {w : List (costAlphabet A).Carrier}
    (h : LeafPosition A d w) : legalPrefix d (w.map digit) := by
  induction h with
  | stop=>exact ⟨_,.nil _⟩
  | fixed _ h _ ih =>
    obtain ⟨q,hq⟩:=ih
    exact ⟨q,.cons h hq⟩
  | family _ h _ ih =>
    obtain ⟨q,hq⟩:=ih
    exact ⟨q,.cons h hq⟩

/-- No admitted leaf is a proper prefix of another admitted leaf.
Therefore ordinary lexicographic comparison and extension-first
comparison agree on the exact leaf domain. -/
theorem LeafPosition.noExtension {A : RelationalOrder.{u}} {d : CostD}
    {w v : List (costAlphabet A).Carrier} (h : LeafPosition A d w)
    (hv : LeafPosition A d (w++v)) : v=[] := by
  induction h generalizing v with
  | stop h =>
    cases hv with
    | stop =>rfl
    | fixed _ hn _=>rw [leafNoChild h _ _] at hn;contradiction
    | family _ hn _=>rw [leafNoChild h _ _] at hn;contradiction
  | fixed hf hn h ih =>
    cases hv with
    | fixed hf' hn' hv =>
      obtain ⟨_,he⟩:=nextUnique hn hn'
      subst he
      exact ih hv
  | family hf hn h ih =>
    cases hv with
    | family hf' hn' hv =>
      obtain ⟨_,he⟩:=nextUnique hn hn'
      subst he
      exact ih hv

def costPositionOrder (A : RelationalOrder.{u}) (d : CostD) : RelationalOrder.{u} :=
  (RelationalOrder.historyLex (costAlphabet A)).suborder (LeafPosition A d)

theorem costPositionWF (A : RelationalOrder.{u}) (hA : WellFounded A.lt) (d : CostD)
    (h : Acc CostStep d) : WellFounded (costPositionOrder A d).lt := by
  let Q := (RelationalOrder.historyLex (costAlphabet A)).suborder (fun w=>legalPrefix d (w.map digit))
  let f : (costPositionOrder A d).Carrier→Q.Carrier := fun ⟨w,hw⟩=>⟨w,hw.prefix⟩
  apply Subrelation.wf (r:=InvImage Q.lt f) (fun {_ _} h=>h)
  exact InvImage.wf f (labelledHistoryWF _ (costAlphabetWF A hA) _ digit (legalPrefix_closed _) (prefixWF h))

theorem typedCostPositionWF (A : RelationalOrder.{u}) (hA : WellFounded A.lt)
    {g m a} (d : Aperture.Tier.Native.CBV g [] m a) :
    WellFounded (costPositionOrder A (.root (emit m))).lt :=
  costPositionWF A hA _ (typedRootAcc d)

#print axioms LeafPosition.noExtension
#print axioms typedCostPositionWF
end FiniteTrace.LazyMajorant
