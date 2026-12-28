import GradedClocks.Internal.ApertureTierLedger
import GradedClocks.Internal.ApertureTierSourceCost

/-! The common cap now requires only bounds read before either program
translation. The independent library must also be charged. -/
namespace Aperture.Tier.Native.Ask
open Pure.Online (Library Test)
open Descent (Order descent Stream reads)
open Factor (used)
variable {e : Test} {g m H P Q : Nat}

def sourceGuard (Q P : Nat) := 3 * max Q (8*P+35) + 6

/-- Embedding the old reader never needs a specialization above 1.
Use a quiet source to isolate its exact contribution. -/
theorem libraryGrade (L : Library e) : libraryCost true L ≤ 1 := by
  let q : Source 0 := ⟨.zero,.zero⟩
  have h := (lower L q).grade
  have z := congrArg Prod.fst (directIndex L q)
  change used (lower L q).proof = max (libraryCost true L) _ at z
  rw [z] at h
  exact (Nat.max_le.mp h).1

variable (L : Library e) (w : Source g)

theorem actual :
    used (lower L w).proof = max (libraryCost true L) (requests w.typed) := by
  have z := congrArg Prod.fst (directIndex L w)
  change used (lower L w).proof = max (libraryCost true L) (charge true w.typed false) at z
  exact z.trans (congrArg _ (requested w.typed false))

theorem sandwich :
    3 * max (libraryCost false L) (live w.typed) + 6 ≤ width L w ∧
      width L w ≤ sourceGuard (libraryCost false L) (live w.typed) := by
  have z := congrArg Prod.snd (directIndex L w)
  change width L w = 3 * max (libraryCost false L) (charge false w.typed false) + 6 at z
  have h := typedWindow w.typed false
  unfold Window at h
  unfold sourceGuard
  omega

theorem preGrade (u : requests w.typed ≤ m) : used (lower L w).proof ≤ max 1 m := by
  rw [actual]
  have := libraryGrade L
  omega

theorem preWidth (lib : libraryCost false L ≤ Q) (h : live w.typed ≤ P) :
    width L w ≤ sourceGuard Q P := by
  refine Nat.le_trans (sandwich L w).2 ?_
  unfold sourceGuard
  omega

theorem unmarked (lib : libraryCost false L ≤ Q) (u : requests w.typed ≤ m)
    (h : header w.typed ≤ H) :
    width L w ≤ sourceGuard Q (Scan.Tower.budget m H) :=
  preWidth L w lib (tower w.typed u h)

theorem throughTwo (lib : libraryCost false L ≤ Q) (u : requests w.typed ≤ 2)
    (h : marked w.typed ≤ H) : width L w ≤ sourceGuard Q (2*H) :=
  preWidth L w lib (small w.typed u h)

/-- Q, m and P are common bounds; none depends on the stream.
P can be supplied by tower, small or proper on the original program. -/
theorem prepaid (lib : libraryCost false L ≤ Q) (u : requests w.typed ≤ m)
    (h : live w.typed ≤ P) (ok : Correct e w) :
    let d := sourceGuard Q P
    let fitsAt := preWidth L w lib h
    let body := Graded.Raw.annotate (emitted L w) (fits L w fitsAt)
    Graded.Clean (Graded.Raw.rules body) Graded.start ∧
    Failure.Exact e (outcome L w fitsAt false) ∧
    Tree.Below (outcome L w fitsAt false) (Graded.cap (max 1 m) d false) ∧
    Tree.Below (outcome L w fitsAt true) (Graded.cap (max 1 m) d true) := by
  have le := preWidth L w lib h
  have paid := bounded (lower L w).proof (preGrade L w u) le
  exact ⟨paid.1,(funded L w le ok).2.1,paid.2.2.2⟩

theorem sourceOrder (lib : libraryCost false L ≤ Q) (u : requests w.typed ≤ m)
    (h : header w.typed ≤ H) (ok : Correct e w)
    (E : Order) (same : ∀ y x, e y x = 1 ↔ E.lt y x) :
    Tree.Below (descent E)
      (Graded.cap (max 1 m) (sourceGuard Q (Scan.Tower.budget m H)) false) := by
  rw [← orderTree L w (unmarked L w lib u h) ok E same]
  exact (prepaid L w lib u (tower w.typed u h) ok).2.2.1

theorem sourceDelivery (lib : libraryCost false L ≤ Q) (u : requests w.typed ≤ m)
    (h : live w.typed ≤ P) (ok : Correct e w) (r : Stream) :
    let d := sourceGuard Q P
    let le := preWidth L w lib h
    let k := used (lower L w).proof
    let body := Graded.Raw.annotate (emitted L w) (fits L w le)
    ∃ (i : Nat) (x : Graded.Raw.Value k d) (es xs : List Event),
      Failure.Bad e r i ∧ reads (outcome L w le false) r = i + 2 ∧
      Graded.Trace (Graded.Raw.rules body) Graded.Raw.sourceLabel Graded.start es (.run x []) ∧
      Graded.Delivered d x ∧
      Graded.Trace (Graded.clock (max 1 m) d) Graded.clockLabel Graded.start xs
        (.run (Graded.Raw.erase x) []) ∧
      Graded.Delivered d (Graded.Raw.erase x) ∧
      xs.map Event.external = es ∧ xs.length = es.length ∧
      es.flatMap Event.answers = Graded.prefixOf (i+2) r ∧
      xs.flatMap Event.answers = Graded.prefixOf (i+2) r := by
  obtain ⟨i,bad,count⟩ := (prepaid L w lib u h ok).2.1 r
  obtain ⟨_,x,es,xs,raw,del,clk,endMark,ev,len,p,q⟩ :=
    everyDelivery (lower L w).proof (preGrade L w u) (preWidth L w lib h) r
  have z := congrArg (fun n => Graded.prefixOf n r) count
  exact ⟨i,x,es,xs,bad,count,raw,del,clk,endMark,ev,len,p.trans z,q.trans z⟩

end Aperture.Tier.Native.Ask
