import OrdinalAnalysisExamples.ComparisonDegree

/-! Exact root rank omega, and the oracle-relative exact residual rank
function, using actual child relations (no phantom invalid branches). -/
set_option autoImplicit false
set_option warningAsError true
namespace OrdinalProperties.RelativeSearch
open OrdinalProperties.Cover

def child (h : Hit) (y x : Node) : Prop := Edge h x y

def natTop (a b : Option Nat) : Prop :=
  match a,b with
  | some a,some b => a < b
  | some _,none => True
  | _,_ => False

theorem natTopWF : WellFounded natTop := by
  have acc : ∀ n, Acc natTop (some n) := by
    intro n
    induction n using Nat.strongRecOn with
    | _ n ih =>
      constructor
      intro y less
      cases y with
      | none => contradiction
      | some k => exact ih k less
  constructor
  intro x
  cases x with
  | some n => exact acc n
  | none =>
    constructor
    intro y less
    cases y with
    | none => contradiction
    | some n => exact acc n

theorem natTopTrans {a b c : Option Nat} : natTop a b → natTop b c → natTop a c := by
  cases a <;> cases b <;> cases c <;> simp [natTop]; omega

theorem nodeWF (h : Hit) : WellFounded (child h) :=
  Subrelation.wf (fun e => strict e) ((InvImage.wf label beforeWF))

def exactMark {h : Hit} (w : Times h) : Node → Option Nat
  | .root => none
  | n => some (w.bound.labelling.label n)

theorem markDrops {h : Hit} (w : Times h) {a b : Node} (e : child h a b) :
    natTop (exactMark w a) (exactMark w b) := by
  cases e with
  | ask => trivial
  | reply n t => exact w.bound.labelling.drops (.reply n t) (by simp)
  | tick more => exact w.bound.labelling.drops (.tick more) (by simp)

theorem markLocal {h : Hit} (w : Times h) : Local natTop (exactMark w) (r:=child h) := by
  intro a b lt
  cases b with
  | none => cases a <;> contradiction
  | some k =>
    cases a with
    | root =>
      refine ⟨.first k,.ask k,Or.inr ?_⟩
      change k < max k (w.time k)+1
      have := Nat.le_max_left k (w.time k)
      omega
    | first n =>
      change k < w.bound.value n+1 at lt
      refine ⟨.tail n (w.bound.value n) 0,.reply n _,?_⟩
      change some k = some (work h n (w.bound.value n)-0) ∨
        natTop (some k) (some (work h n (w.bound.value n)-0))
      rw [w.attained]
      simp [natTop]
      omega
    | tail n t j =>
      change k < work h n t - j at lt
      refine ⟨.tail n t (j+1),.tick (by omega),?_⟩
      change some k = some (work h n t - (j+1)) ∨
        natTop (some k) (some (work h n t - (j+1)))
      simp [natTop]
      omega

theorem exactRanks {h : Hit} (w : Times h) :
    Exact natTop natTopWF (exactMark w) (r:=child h) (wr:=nodeWF h) := by
  exact localToExact natTop natTopWF natTopTrans (exactMark w) (markDrops w) (markLocal w)

theorem timeExists {h : Hit} (unique : ∀ n i j, h n i = true → h n j = true → i=j) :
    Nonempty (Times h) := by
  classical
  let time := fun n => if ex : ∃ t, h n t = true then Classical.choose ex else 0
  refine ⟨⟨time,?_,?_⟩⟩
  · intro n t ht
    unfold time
    have ex : ∃ t, h n t = true := ⟨t,ht⟩
    rw [dite_eq_left ex]
    exact unique n _ _ (Classical.choose_spec ex) ht
  · intro n hn
    unfold time at hn ⊢
    split
    · rename_i ex
      exact Classical.choose_spec ex
    · rename_i absent
      simp [absent] at hn

/-- The rank at the root is exactly the new top in 1+omega: the finite
positions themselves are the ordinary naturals. -/
theorem exactRoot {h : Hit} (unique : ∀ n i j, h n i = true → h n j = true → i=j) :
    LeRank (child h) natTop (nodeWF h) Node.root none ∧
    LeRank natTop (child h) natTopWF none Node.root := by
  obtain ⟨w⟩ := timeExists unique
  exact exactRanks w .root

theorem labellingExactOfTime {O : Oracle} {h : Hit} (hp : Primrec₂ h)
    (w : Times h) (wc : TotalIn O w.time) :
    TotalIn O (fun k => w.bound.labelling.label (nodeDecode k)) := by
  exact labelFromBoundComputable hp w.bound (binary Primrec.nat_max (prim Primrec.id) wc)

def effectiveExactRanks (O : Oracle) (h : Hit) : Prop :=
  ∃ w : Times h, TotalIn O (fun k => w.bound.labelling.label (nodeDecode k))

theorem exactRanksDegree {O : Oracle} {h : Hit} (hp : Primrec₂ h)
    (unique : ∀ n i j, h n i = true → h n j = true → i=j) :
    effectiveExactRanks O h ↔ Decides O (fun n => ∃ t, h n t = true) := by
  constructor
  · rintro ⟨w,wc⟩
    exact labellingLower hp ⟨w.bound.labelling,wc⟩
  · intro dec
    obtain ⟨w,wc⟩ := timesOfDecision hp unique dec
    exact ⟨w,labellingExactOfTime hp w wc⟩

#print axioms exactRoot
#print axioms exactRanks
#print axioms exactRanksDegree
end OrdinalProperties.RelativeSearch
