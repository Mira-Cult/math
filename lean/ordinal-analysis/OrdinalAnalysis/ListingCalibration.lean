import OrdinalAnalysis.ListingOrder

/-! Exact finite-prefix embedding for the actual listing order. The
ordered-sum certificate constructors supply their actual carrier
injections. The prefix map is ordinary numerical recursion, not a
postulated calibration. -/
set_option autoImplicit false
set_option warningAsError true
namespace OrdinalProperties.Listing.Certificates

variable {T : Certificates} (B : T.Builders)

/-- Semantics of the two proof-producing order constructors. This data
expresses the fact that the constructors really certify a singleton
and an ordered sum, rather than arbitrary accepted objects. -/
structure SumSemantics where
  point : Nat
  pointLegal : T.legal B.unitCode point = true
  left : Nat → Nat → Nat → Nat
  right : Nat → Nat → Nat → Nat
  leftLegal : ∀ x y a, T.legal x a = true →
    T.legal (B.orderedSumCode x y) (left x y a) = true
  rightLegal : ∀ x y a, T.legal y a = true →
    T.legal (B.orderedSumCode x y) (right x y a) = true
  leftPrior : ∀ x y a b, T.legal x a = true → T.legal x b = true →
    T.prior x a b = true →
    T.prior (B.orderedSumCode x y) (left x y a) (left x y b) = true
  rightPrior : ∀ x y a b, T.legal y a = true → T.legal y b = true →
    T.prior y a b = true →
    T.prior (B.orderedSumCode x y) (right x y a) (right x y b) = true
  cross : ∀ x y a b, T.legal x a = true → T.legal y b = true →
    T.prior (B.orderedSumCode x y) (left x y a) (right x y b) = true

namespace SumSemantics
variable (M : SumSemantics B)

def blockMap (p : Nat) : Option Nat → Nat
  | some a => M.left p B.unitCode a
  | none => if T.accepted p then M.right p B.unitCode M.point else M.point

theorem blockLegal (p : Nat) (i : Option Nat) (h : T.localLegal p i) :
    T.legal (Builders.blockCode T B p) (M.blockMap B p i) = true := by
  cases i with
  | none =>
    by_cases ok : T.accepted p = true
    · simpa [Builders.blockCode,blockMap,ok] using M.rightLegal p B.unitCode _ M.pointLegal
    · simpa [Builders.blockCode,blockMap,ok] using M.pointLegal
  | some a =>
    obtain ⟨ok,ha⟩ := h
    simpa [Builders.blockCode,blockMap,ok] using M.leftLegal p B.unitCode a ha

theorem blockPrior (p : Nat) (a b : Option Nat)
    (ha : T.localLegal p a) (hb : T.localLegal p b)
    (h : T.localBefore p a b) :
    T.prior (Builders.blockCode T B p) (M.blockMap B p a) (M.blockMap B p b) = true := by
  cases a with
  | none => contradiction
  | some a =>
    obtain ⟨ok,la⟩ := ha
    cases b with
    | none =>
      simpa [Builders.blockCode,blockMap,ok] using M.cross p B.unitCode a M.point la M.pointLegal
    | some b =>
      simpa [Builders.blockCode,blockMap,ok] using M.leftPrior p B.unitCode a b la hb.2 h

/-- Numeric encoder for any element of a fixed finite prefix.
No rank predicate or search for a proof is used in the recursion. -/
def prefixMap : Nat → Nat → Option Nat → Nat
  | 0, _, a => M.blockMap B 0 a
  | d+1, p, a =>
    if p ≤ d then
      M.left (Builders.prefixCode T B d) (Builders.blockCode T B (d+1)) (prefixMap d p a)
    else M.right (Builders.prefixCode T B d) (Builders.blockCode T B (d+1)) (M.blockMap B (d+1) a)

theorem prefixLegal (d p : Nat) (i : Option Nat) (le : p ≤ d) (h : T.localLegal p i) :
    T.legal (Builders.prefixCode T B d) (M.prefixMap B d p i) = true := by
  induction d with
  | zero =>
    have e : p = 0 := by omega
    subst p
    exact M.blockLegal B 0 i h
  | succ d ih =>
    by_cases l : p ≤ d
    · simp only [prefixMap,l,ite_true,Builders.prefixCode]
      exact M.leftLegal _ _ _ (ih l)
    · have e : p = d+1 := by omega
      subst p
      simp only [prefixMap,l,ite_false,Builders.prefixCode]
      exact M.rightLegal _ _ _ (M.blockLegal B _ _ h)

theorem prefixPrior (d : Nat) (a b : Item)
    (ha : T.valid a) (hb : T.valid b)
    (la : a.1 ≤ d) (lb : b.1 ≤ d) (lt : T.less a b) :
    T.prior (Builders.prefixCode T B d)
      (M.prefixMap B d a.1 a.2) (M.prefixMap B d b.1 b.2) = true := by
  induction d with
  | zero =>
    have ea : a.1 = 0 := by omega
    have eb : b.1 = 0 := by omega
    have h : T.localBefore 0 a.2 b.2 := by
      rcases lt with h | ⟨_,h⟩
      · omega
      · rw [ea] at h; exact h
    unfold prefixMap Builders.prefixCode
    exact M.blockPrior B 0 _ _ (ea ▸ ha) (eb ▸ hb) h
  | succ d ih =>
    by_cases l : a.1 ≤ d <;> by_cases r : b.1 ≤ d
    · simp only [prefixMap,l,r,ite_true,Builders.prefixCode]
      exact M.leftPrior _ _ _ _ (M.prefixLegal B _ _ _ l ha)
        (M.prefixLegal B _ _ _ r hb) (ih l r)
    · have e : b.1 = d+1 := by omega
      simp only [prefixMap,l,r,ite_true,ite_false,Builders.prefixCode]
      exact M.cross _ _ _ _ (M.prefixLegal B _ _ _ l ha)
        (M.blockLegal B _ _ (e ▸ hb))
    · exfalso
      rcases lt with h | ⟨h,_⟩ <;> omega
    · have ea : a.1 = d+1 := by omega
      have eb : b.1 = d+1 := by omega
      have h : T.localBefore (d+1) a.2 b.2 := by
        rcases lt with h | ⟨_,h⟩
        · omega
        · rw [ea] at h; exact h
      simp only [prefixMap,l,r,ite_false,Builders.prefixCode]
      exact M.rightPrior _ _ _ _ (M.blockLegal B _ _ (ea ▸ ha))
        (M.blockLegal B _ _ (eb ▸ hb))
        (M.blockPrior B _ _ _ (ea ▸ ha) (eb ▸ hb) h)

def prefixEmbedding (d : Nat) (a : T.Prefix d) : T.Carrier (Builders.prefixCode T B d) :=
  ⟨M.prefixMap B d a.val.val.1 a.val.val.2,
    M.prefixLegal B _ _ _ a.property a.val.property⟩

theorem prefixEmbeddingPreserves (d : Nat) (a b : T.Prefix d)
    (h : T.listingBefore a.val b.val) :
    T.before (Builders.prefixCode T B d) (M.prefixEmbedding B d a) (M.prefixEmbedding B d b) :=
  M.prefixPrior B d a.val.val b.val.val a.val.property b.val.property a.property b.property h


/-- A top added to an actual ordered carrier; its decreasing-history tree
has the rank of that carrier. -/
def rootedBefore {A : Type} (lt : A → A → Prop) :
    Option A → Option A → Prop
  | some a, some b => lt a b
  | some _, none => True
  | _, _ => False

theorem rootedWF {A : Type} {lt : A → A → Prop} (wf : WellFounded lt) :
    WellFounded (rootedBefore lt) := by
  have aux (x : A) : Acc (rootedBefore lt) (some x) := by
    induction x using wf.induction with
    | h x ih =>
      constructor
      intro y hy
      cases y with
      | none => contradiction
      | some y => exact ih y hy
  constructor
  intro x
  cases x with
  | some x => exact aux x
  | none =>
    constructor
    intro y hy
    cases y with
    | none => contradiction
    | some y => exact aux y

abbrev listedRel := rootedBefore T.listingBefore
abbrev provedRel (p : Nat) := rootedBefore (T.before p)

def rootEmbed (p : Nat) (ok : T.accepted p = true) :
    Option (T.Carrier p) → Option T.Listing
  | none => none
  | some a => some (T.embed p ok a)

theorem rootEmbedPreserves (p : Nat) (ok : T.accepted p = true)
    {a b : Option (T.Carrier p)} (h : provedRel (T:=T) p a b) :
    listedRel (T:=T) (rootEmbed (T:=T) p ok a) (rootEmbed (T:=T) p ok b) := by
  cases a with
  | none => contradiction
  | some a =>
    cases b with
    | none => trivial
    | some b => exact (T.embedExact p ok a b).mpr h

theorem prefixRankBound
    (sound : ∀ p, T.accepted p = true → WellFounded (T.before p))
    (d : Nat) (a : T.Listing) (ha : a.val.1 ≤ d) :
    Cover.LeRank (listedRel (T:=T)) (provedRel (T:=T) (Builders.prefixCode T B d))
      (rootedWF (T.listingWF sound)) (some a)
      (some (M.prefixEmbedding B d ⟨a,ha⟩)) := by
  induction a using (T.listingWF sound).induction with
  | h a ih =>
    apply Cover.unfoldLe.mpr
    intro child pred
    cases child with
    | none => contradiction
    | some b =>
      have hb : b.val.1 ≤ d := by
        change T.less b.val a.val at pred
        rcases pred with lt | ⟨eq,_⟩ <;> omega
      refine ⟨some (M.prefixEmbedding B d ⟨b,hb⟩), ?_,ih b pred hb⟩
      exact M.prefixEmbeddingPreserves B d ⟨b,hb⟩ ⟨a,ha⟩ pred

include B M in
/-- Exact equality of upper-bound predicates: the actual order listing
root is bounded by u iff every accepted order's root is bounded by u.
This constructs both directions using concrete block embeddings and the
actual recursively constructed finite-prefix certificates. -/
theorem exactCalibration
    (sound : ∀ p, T.accepted p = true → WellFounded (T.before p))
    {A : Type} (lt : A → A → Prop) (u : A) :
    Cover.LeRank (listedRel (T:=T)) lt (rootedWF (T.listingWF sound)) none u ↔
    ∀ p, ∀ ok : T.accepted p = true,
      Cover.LeRank (provedRel (T:=T) p) lt (rootedWF (sound p ok)) none u := by
  constructor
  · intro b p ok
    have emb := Cover.labelUpper (wr := rootedWF (sound p ok))
      (rootEmbed (T:=T) p ok) (rootEmbedPreserves p ok) none
    exact Cover.rankTrans emb b
  · intro upper
    apply Cover.unfoldLe.mpr
    intro x legal
    cases x with
    | none => contradiction
    | some a =>
      let d := a.val.1
      let p := Builders.prefixCode T B d
      have h : T.accepted p = true := Builders.prefixAccepted T B d
      have bound := M.prefixRankBound B sound d a (Nat.le_refl _)
      have rel := upper p h
      obtain ⟨v, hv, hv'⟩ := Cover.unfoldLe.mp rel
        (some (M.prefixEmbedding B d ⟨a,Nat.le_refl _⟩)) trivial
      exact ⟨v,hv,Cover.rankTrans bound hv'⟩

#print axioms prefixRankBound
#print axioms exactCalibration
#print axioms prefixPrior
#print axioms prefixEmbeddingPreserves
end SumSemantics
end OrdinalProperties.Listing.Certificates
