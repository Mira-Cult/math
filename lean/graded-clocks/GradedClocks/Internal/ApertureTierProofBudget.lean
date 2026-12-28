import GradedClocks.Internal.ApertureTierProofOracle
import GradedClocks.Internal.ApertureTierSourceBudget

/-! Finite source to an explicit launch pair. The computation sees the
proof, relation code and library. No stream, well-order proof, fuel or
interpreted query tree appears in that computation. The requesting
grade and prescribed width are exact for this particular translation,
not a minimum over equivalent programs. -/
namespace Aperture.Tier.Source.Target
open Z3Source Bridge Descent
open Pure.Online (library)

variable {n : Nat} (i : Input n)

def budget : Nat × Nat := Native.Ask.launch (library i.code) (oracle i)

def typed := Native.Ask.lower (library i.code) (oracle i)
def program := Native.Ask.emitted (library i.code) (oracle i)

theorem measured :
    (Factor.used (typed i).proof, guardFor (typed i).proof) = budget i :=
  Native.Ask.directIndex (library i.code) (oracle i)

private theorem getGrade {a b : Nat} {p : Nat × Nat} (h : (a,b) = p) : a = p.1 :=
  congrArg Prod.fst h
private theorem getWidth {a b : Nat} {p : Nat × Nat} (h : (a,b) = p) : b = p.2 :=
  congrArg Prod.snd h

theorem gradeEq : Factor.used (typed i).proof = (budget i).1 :=
  getGrade (measured i)

theorem widthEq : guardFor (typed i).proof = (budget i).2 :=
  getWidth (measured i)

theorem gradeBound : (budget i).1 ≤ ceiling n := by
  have h := Native.Ask.preGrade (library i.code) (oracle i) (Native.Ask.usedLe (oracle i).typed)
  rw [← gradeEq]
  exact Nat.le_trans h (Nat.max_le.mpr ⟨one n,Nat.le_refl _⟩)

theorem widthRange :
    let Q := Native.Ask.libraryCost false (library i.code)
    let P := Native.Ask.live (oracle i).typed
    3 * max Q P + 6 ≤ (budget i).2 ∧ (budget i).2 ≤ 3 * max Q (8*P+35) + 6 := by
  rw [← widthEq]
  exact Native.Ask.sandwich (library i.code) (oracle i)

theorem fits : (program i).width ≤ (budget i).2 :=
  admits (typed i).proof (Nat.le_of_eq (widthEq i))

noncomputable def tree (pulse : Bool) :=
  Graded.Raw.runTree (program i) (fits i) pulse

theorem reader :
    tree i false = Cache.reader (test i.code) (oracle i).tree [] :=
  Native.Ask.reader (library i.code) (oracle i) (Nat.le_of_eq (widthEq i))

theorem first : Failure.Exact (test i.code) (tree i false) := by
  rw [reader]
  exact Native.Ask.first (oracle i) (correct i)

theorem funded :
    Graded.Clean (Graded.Raw.rules (Graded.Raw.annotate (program i) (fits i))) Graded.start ∧
    Failure.Exact (test i.code) (tree i false) ∧
    ∀ pulse, Tree.Below (tree i pulse) (Graded.cap (budget i).1 (budget i).2 pulse) := by
  have h := bounded (typed i).proof (Nat.le_of_eq (gradeEq i)) (Nat.le_of_eq (widthEq i))
  refine ⟨h.1,first i,?_⟩
  intro pulse
  cases pulse with
  | false => exact h.2.2.2.1
  | true => exact h.2.2.2.2

theorem delivered (g : Stream) :
    let k := Factor.used (typed i).proof
    let d := (budget i).2
    let body := Graded.Raw.annotate (program i) (fits i)
    ∃ (m : Nat) (x : Graded.Raw.Value k d) (es xs : List Event),
      Failure.Bad (test i.code) g m ∧ reads (tree i false) g = m + 2 ∧
      Graded.Trace (Graded.Raw.rules body) Graded.Raw.sourceLabel Graded.start es (.run x []) ∧
      Graded.Delivered d x ∧
      Graded.Trace (Graded.clock (budget i).1 d) Graded.clockLabel Graded.start xs
        (.run (Graded.Raw.erase x) []) ∧
      Graded.Delivered d (Graded.Raw.erase x) ∧
      xs.map Event.external = es ∧ xs.length = es.length ∧
      es.flatMap Event.answers = Graded.prefixOf (m+2) g ∧
      xs.flatMap Event.answers = Graded.prefixOf (m+2) g := by
  obtain ⟨m,bad,count⟩ := first i g
  obtain ⟨_,x,es,xs,raw,del,clk,endMark,ev,len,p,q⟩ :=
    everyDelivery (typed i).proof (Nat.le_of_eq (gradeEq i)) (Nat.le_of_eq (widthEq i)) g
  have z := congrArg (fun r => Graded.prefixOf r g) count
  exact ⟨m,x,es,xs,bad,count,raw,del,clk,endMark,ev,len,p.trans z,q.trans z⟩

theorem wellFounded : WellFounded (fun y x => test i.code y x = 1) :=
  (first i).wellFounded

theorem orderCap (E : Order) (same : ∀ y x, test i.code y x = 1 ↔ E.lt y x) :
    tree i false = descent E ∧
    Tree.Below (descent E) (Graded.cap (budget i).1 (budget i).2 false) := by
  have e : tree i false = descent E :=
    Native.Ask.orderTree (library i.code) (oracle i) (Nat.le_of_eq (widthEq i)) (correct i) E same
  exact ⟨e,e ▸ (funded i).2.2 false⟩

def read? (n : Nat) (p : PR 2) (d : Pf) : Option (Input n) :=
  if h : infer (Ctx.empty n) d = some ⟨[],[WO (Formula.formula p)]⟩ then some ⟨p,d,h⟩ else none

def budget? (n : Nat) (p : PR 2) (d : Pf) : Option (Nat × Nat) := (read? n p d).map budget

theorem accepted : budget? n i.code i.proof = some (budget i) := by
  unfold budget? read?
  rw [dite_eq_left i.checked]
  rfl

theorem rejected (n : Nat) (p : PR 2) (d : Pf) :
    budget? n p d = none ↔ infer (Ctx.empty n) d ≠ some ⟨[],[WO (Formula.formula p)]⟩ := by
  unfold budget? read?
  split <;> simp_all

theorem certified (n : Nat) (p : PR 2) (d : Pf) (k b : Nat)
    (h : budget? n p d = some (k,b)) :
    ∃ w : Input n, w.code = p ∧ w.proof = d ∧ budget w = (k,b) ∧ k ≤ ceiling n ∧
      (program w).width ≤ b ∧ Failure.Exact (test p) (tree w false) ∧
      ∀ pulse, Tree.Below (tree w pulse) (Graded.cap k b pulse) := by
  unfold budget? read? at h
  split at h
  · next e =>
      let w : Input n := ⟨p,d,e⟩
      have z : budget w = (k,b) := Option.some.inj h
      have kg := gradeBound w
      have sw := fits w
      have paid := (funded w).2.2
      rw [z] at kg sw paid
      exact ⟨w,rfl,rfl,z,kg,sw,first w,paid⟩
  · contradiction

end Aperture.Tier.Source.Target
