import OrdinalAnalysisExamples.CoverSearch

/-! Decidable PR-subdomain order extension by placing invalid codes after
all valid codes. Every valid point keeps its exact set of predecessors.
This allows the all-N numerical local-search/comparison construction
to be applied without changing the rank of any legal label. -/
set_option autoImplicit false
set_option warningAsError true
namespace OrdinalProperties.DomainExtension

structure Domain where
  legal : Nat → Bool
  less : Nat → Nat → Bool

namespace Domain
variable (D : Domain)
abbrev Carrier := {n : Nat // D.legal n = true}
def lt (a b : D.Carrier) := D.less a.val b.val = true

def extend (a b : Nat) : Bool :=
  if D.legal a then
    if D.legal b then D.less a b else true
  else
    if D.legal b then false else a < b

theorem belowValid {a b : Nat} (hb : D.legal b = true) :
    D.extend a b = true ↔ D.legal a = true ∧ D.less a b = true := by
  cases ha : D.legal a <;> simp [extend,ha,hb]

theorem legalPreserve {a b : D.Carrier} :
    D.extend a.val b.val = true ↔ D.lt a b := by
  simp [extend,lt,a.property,b.property]

theorem chain (origin : ∀ {a b c : D.Carrier}, D.lt a b → D.lt b c → D.lt a c)
    {x y z : Nat} (h : D.extend x y = true) (k : D.extend y z = true) :
    D.extend x z = true := by
  cases hx : D.legal x <;> cases hy : D.legal y <;> cases hz : D.legal z <;>
    simp [extend,hx,hy,hz] at h k ⊢
  · omega
  · exact origin (a:=⟨x,hx⟩) (b:=⟨y,hy⟩) (c:=⟨z,hz⟩) h k

theorem linear (origin : ∀ x y : D.Carrier, x = y ∨ D.lt x y ∨ D.lt y x)
    (x y : Nat) : x = y ∨ D.extend x y = true ∨ D.extend y x = true := by
  cases hx : D.legal x <;> cases hy : D.legal y <;> simp [extend,hx,hy]
  · omega
  · obtain eq | h | h := origin ⟨x,hx⟩ ⟨y,hy⟩
    · exact Or.inl (congrArg Subtype.val eq)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)

theorem wf (origin : WellFounded D.lt) :
    WellFounded (fun a b => D.extend a b = true) := by
  have legalAcc (a : D.Carrier) : Acc (fun a b => D.extend a b = true) a.val := by
    induction a using origin.induction with
    | h a ih =>
      constructor
      intro b h
      obtain ⟨hb,lt⟩ := (D.belowValid a.property).mp h
      exact ih ⟨b,hb⟩ lt
  constructor
  intro a
  induction a using Nat.strongRecOn with
  | _ a ih =>
    by_cases ok : D.legal a = true
    · exact legalAcc ⟨a,ok⟩
    · constructor
      intro b h
      by_cases hb : D.legal b = true
      · exact legalAcc ⟨b,hb⟩
      · have lt : b < a := by simpa [extend,ok,hb] using h
        exact ih b lt

/-- If the current point is legal, no illegal code can occur as a
successor in the canonical decreasing-history tree. -/
theorem descentValid (a : D.Carrier) (h : List Nat)
    (ok : CoverSearch.descentLegal D.extend a.val h) :
    D.legal (CoverSearch.endpoint a.val h) = true := by
  induction h with
  | nil => exact a.property
  | cons n h ih =>
    have h1 := ih ok.1
    exact ((D.belowValid h1).mp ok.2).1


/-- Exact rank preservation of every legal position, not just an
embedding of a cofinal subset. -/
theorem sameLegalRank (origin : WellFounded D.lt) (a : D.Carrier) :
    Cover.LeRank D.lt (fun x y => D.extend x y = true) origin a a.val ∧
    Cover.LeRank (fun x y => D.extend x y = true) D.lt (D.wf origin) a.val a := by
  refine ⟨Cover.labelUpper (wr:=origin) Subtype.val (fun h => (D.legalPreserve).mpr h) a,?_⟩
  induction a using origin.induction with
  | h a ih =>
    apply Cover.unfoldLe.mpr
    intro b pred
    obtain ⟨ok,lt⟩ := (D.belowValid a.property).mp pred
    exact ⟨⟨b,ok⟩,lt,ih ⟨b,ok⟩ lt⟩

theorem exactEquivalent {A : Type} {r : A → A → Prop} (wr : WellFounded r)
    (origin : WellFounded D.lt) (v : A → D.Carrier) :
    Cover.Exact D.lt origin v (r:=r) (wr:=wr) ↔
      Cover.Exact (fun x y => D.extend x y = true) (D.wf origin)
        (fun a => (v a).val) (r:=r) (wr:=wr) := by
  constructor
  · intro exactness a
    obtain ⟨l,u⟩ := exactness a
    obtain ⟨up,down⟩ := D.sameLegalRank origin (v a)
    exact ⟨Cover.rankTrans l up,Cover.rankTrans down u⟩
  · intro exactness a
    obtain ⟨l,u⟩ := exactness a
    obtain ⟨up,down⟩ := D.sameLegalRank origin (v a)
    exact ⟨Cover.rankTrans l down,Cover.rankTrans up u⟩

#print axioms sameLegalRank
#print axioms exactEquivalent
#print axioms belowValid
#print axioms wf
#print axioms descentValid
end Domain
end OrdinalProperties.DomainExtension
