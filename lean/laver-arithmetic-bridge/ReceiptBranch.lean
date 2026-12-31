import ReceiptCode
import ReceiptTree

/-! Exact child relation on the least-receipt paths and the
rank-preserving diagonal repetition of reply occurrences. -/
namespace NativeQuery.ReceiptBranch
open Aperture Aperture.MarkerAddress Aperture.Tree
open NativeQuery.ReceiptCode

def Child (M : Interface) (q a b : Nat) : Prop :=
  ∃ t r, check M q (decodePath (a+2)) = some t ∧
    accepts M t r = true ∧ b = rawWord (decodePath (a+2) ++ [r])

/-- Index-word extension by one symbol, with both paths accepted,
forces literal extension by one canonical receipt. -/
theorem appendOneOfIndex (M : Interface) (q : Nat) (p s : Path)
    (hp : valid M q p = true) (hs : valid M q s = true)
    (i : Nat) (e : indexWord s = indexWord p ++ [i]) :
    ∃ r : Receipt, s = p ++ [r] ∧ r.1 = i := by
  induction p generalizing q s with
  | nil =>
    cases s with
    | nil => simp [indexWord] at e
    | cons r s =>
      simp [indexWord] at e
      obtain ⟨he,hn⟩ := e
      have hlen := congrArg List.length hn
      simp at hlen
      subst s
      exact ⟨r,rfl,he⟩
  | cons a p ih =>
    cases s with
    | nil => simp [indexWord] at e
    | cons b s =>
      rcases a with ⟨j,c⟩
      rcases b with ⟨j',c'⟩
      simp [indexWord] at e
      obtain ⟨rfl,e'⟩ := e
      have ha : accepts M q (j',c) = true := by
        cases u : accepts M q (j',c) <;> simp_all [valid,check]
      have hb : accepts M q (j',c') = true := by
        cases u : accepts M q (j',c') <;> simp_all [valid,check]
      have hc := canonicalReceipt M q j' c c' ha hb
      subst c'
      have hp' : valid M (status M q j' c - 1) p = true := by
        simpa [valid,check,ha] using hp
      have hs' : valid M (status M q j' c - 1) s = true := by
        simpa [valid,check,ha] using hs
      obtain ⟨r,hr,hri⟩ := ih _ _ hp' hs' e'
      exact ⟨r,by rw [hr]; rfl,hri⟩

theorem childIff (M : Interface) (q a b : Nat) :
    Child M q a b ↔
      legal M q a ∧ legal M q b ∧ ∃ i, wordAt b = wordAt a ++ [i] := by
  constructor
  · rintro ⟨t,r,ht,hr,rfl⟩
    have ha : legal M q a := by simp [legal,valid,ht]
    have e := (step M q t _ r ht hr).1
    refine ⟨ha,?_,r.1,?_⟩
    · simp [legal,rawAddressRoundtrip,valid,e]
    · simp [wordAt,rawAddressRoundtrip,indexWord]
  · rintro ⟨ha,hb,i,e⟩
    obtain ⟨r,he,_⟩ := appendOneOfIndex M q _ _ ha hb i e
    have hv : (check M q (decodePath (a+2))).isSome = true := ha
    cases hc : check M q (decodePath (a+2)) with
    | none => simp [hc] at hv
    | some t =>
      have hbr : valid M q (decodePath (a+2) ++ [r]) = true := by
        unfold legal at hb
        rwa [he] at hb
      have haccept : accepts M t r = true := by
        unfold valid at hbr
        rw [check_append,hc] at hbr
        cases h : accepts M t r <;> simp_all [check]
      refine ⟨t,r,hc,haccept,?_⟩
      rw [←he,rawCodeRoundtrip]

theorem childDecreases (M : Interface) (q a b : Nat) (h : Child M q a b) :
    paddingOrder M q b a = true := by
  obtain ⟨t,r,ht,hr,rfl⟩ := h
  have e := numericStep M q t (decodePath (a+2)) r ht hr
  change beforeCode M q (rawWord (decodePath (a+2) ++ [r])+2)
    (rawWord (decodePath (a+2))+2) = true at e
  rw [rawCodeRoundtrip] at e
  exact e

def repeatReplies (v : Nat → Nat) : Tree Nat → Tree Nat
  | .leaf => .leaf
  | .node f => .node fun i => repeatReplies v (f (v i))

theorem repeatRank (v : Nat → Nat) (surj : ∀ n, ∃ i, v i = n) (t : Tree Nat) :
    Same (repeatReplies v t) t := by
  induction t with
  | leaf => exact ⟨True.intro,True.intro⟩
  | node f ih =>
    constructor
    · intro i
      exact ⟨v i,(ih _).1⟩
    · intro n
      obtain ⟨i,hi⟩ := surj n
      refine ⟨i,?_⟩
      change f n ≼ repeatReplies v (f (v i))
      rw [hi]
      exact (ih n).2

theorem diagonalSurj : ∀ n : Nat, ∃ i : Nat, (Aperture.Batch.decode i).2 = n :=
  fun n => ⟨Aperture.Batch.encode 0 n,by rw [Aperture.Batch.decoded]⟩

theorem diagonalRank (t : Tree Nat) :
    Same (repeatReplies (fun i => (Aperture.Batch.decode i).2) t) t :=
  repeatRank _ diagonalSurj t

#print axioms childIff
#print axioms childDecreases
#print axioms diagonalRank
end NativeQuery.ReceiptBranch
