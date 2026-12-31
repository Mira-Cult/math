import OrdinalAnalysisAdaptersBuchholzMathlib436.GoodsteinBuchholzEncoding
set_option autoImplicit false
namespace OrdinalAnalysis.HereditaryGoodstein
open ParameterFreeReaders.Buchholz ParameterFreeReaders.Buchholz.Relative
local notation "BG" => ParameterFreeReaders.Buchholz.G
local notation "BL" => ParameterFreeReaders.Buchholz.Legal

abbrev GOne := G (@cutLT 1)
def encMajor (t : GOne) := D 1 (enc t.val)
def encMax (t : GOne) := maxWord (BG 0 (encMajor t))
def encPad (t : GOne) := appendPrincipal 1 (enc t.val) (encMax t)
theorem encMajorLegal (t : GOne) : BL (encMajor t) :=
  legalD1 (encLegal t.property) (encBounded t.val)
theorem encMajorBounded (t : GOne) : Bounded 1 (encMajor t) :=
  ⟨by decide,encBounded t.val,trivial⟩

theorem genLegal (n : Nat) (t : Term) (h : BL t) : ∀ q∈BG n t, BL q := by
  induction t with
  | zero=>simp [ParameterFreeReaders.Buchholz.G]
  | cons i a t ia it=>
    intro q hq
    simp only [ParameterFreeReaders.Buchholz.G,List.mem_append] at hq
    rcases hq with hq|hq
    · split at hq
      · simp at hq
      · rcases List.mem_cons.mp hq with rfl|hq
        · exact h.1
        · exact ia h.1 q hq
    · exact it h.2.1 q hq

theorem encMaxLegal (t : GOne) : BL (encMax t) :=
  maxWord_legal _ (genLegal _ _ (encMajorLegal t))
theorem encMaxBounded (t : GOne) : Bounded 1 (encMax t) := by
  rcases maxWord_mem (BG 0 (encMajor t)) with e|e
  · change encMax t=.zero at e;rw [e];trivial
  · exact bounded_G _ _ _ (encMajorBounded t) _ e

theorem appendBounded {m i : Nat} {a t : Term} (hi : i≤m) (ha : Bounded m a) (ht : Bounded m t) :
    Bounded m (appendPrincipal i a t) := by
  induction t with
  | zero=>exact ⟨hi,ha,trivial⟩
  | cons j b t ib it=>
    simp only [appendPrincipal]
    split
    · exact ⟨hi,ha,trivial⟩
    · exact ⟨ht.1,ht.2.1,it ht.2.2⟩

theorem encPadBounded (t : GOne) : Bounded 1 (encPad t) :=
  appendBounded (by decide) (encBounded t.val) (encMaxBounded t)
theorem encMaxLT (t : GOne) : LT (encMax t) (encPad t) := appendPrincipal_gt _ _ _
theorem maxGen (t : GOne) : ∀ q∈BG 0 (encMax t), q∈BG 0 (encMajor t) := by
  intro q hq
  rcases maxWord_mem (BG 0 (encMajor t)) with e|e
  · change encMax t=.zero at e;rw [e] at hq;simp [ParameterFreeReaders.Buchholz.G] at hq
  · exact G_zero_nested _ e hq

theorem encPadLegal (t : GOne) : BL (D 0 (encPad t)) := by
  refine ⟨appendPrincipal_legal _ _ _ (encMajorLegal t) (encMaxLegal t),trivial,?_,trivial⟩
  intro q hq
  have hq' : q∈BG 0 (encMajor t) := by
    rcases appendPrincipal_generators 0 1 (enc t.val) (encMax t) q hq with h|h
    · exact maxGen t q h
    · exact h
  rcases maxWord_bounds _ _ hq' with e|e
  · change q=encMax t at e;rw [e];exact encMaxLT _
  · exact trans e (encMaxLT _)

def encTheta (t : GOne) : OneArg := ⟨encPad t,encPadLegal t,encPadBounded t⟩

theorem encSupportLT (t : GOne) (x : OneArg) (h : x∈support t.val) :
    cutLT x (encTheta t) := by
  have hg : x.val∈BG 0 (encMajor t) := by
    simp [encMajor,D,ParameterFreeReaders.Buchholz.G,encSupport _ _ h]
  rcases maxWord_bounds _ _ hg with e|e
  · change x.val=encMax t at e;change LT x.val (encPad t);rw [e];exact encMaxLT _
  · exact trans e (encMaxLT _)

theorem encMajorLE (t : GOne) : encMajor t=encPad t ∨ LT (encMajor t) (encPad t) := by
  have hmem := (appendPrincipal_letters 1 (enc t.val) (encMax t)).1
  rcases trichotomy (encMajor t) (encPad t) with e|e|e
  · exact .inr e
  · exact .inl e
  · exact False.elim ((irrefl _) (D_lt_iff.mpr (letter_below_single (encPadLegal t).1 e hmem)))

theorem encMajorGenerators {t : GOne} {q : Term} (h : q∈BG 0 (encMajor t)) :
    q=enc t.val ∨ q∈BG 1 (enc t.val) ∨
      ∃ x∈support t.val, q=x.val ∨ q∈BG 0 x.val := by
  simp only [encMajor,D,ParameterFreeReaders.Buchholz.G,Nat.not_lt_zero,ite_false,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|h
  · exact .inl rfl
  · rcases encGenerators t.val q h with e|e
    · exact .inr (.inl e)
    · exact .inr (.inr e)

theorem encCompareLT {a b : GOne} (h : Before cutLT a.val b.val)
    (hs : ∀ x∈support a.val, cutLT x (encTheta b)) : cutLT (encTheta a) (encTheta b) := by
  have he := encBefore h
  have hc : PBefore (1,enc a.val) (1,enc b.val) := Or.inr ⟨rfl,he⟩
  have all : ∀ q∈BG 0 (encMajor a), LT q (encPad b) := by
    intro q hq
    have lift : LT q (encMajor b)→LT q (encPad b) := by
      intro hh
      rcases encMajorLE b with e|e
      · rwa [e] at hh
      · exact trans hh e
    rcases encMajorGenerators hq with rfl|h|⟨x,hx,h⟩
    · exact lift (trans he (D1Above (encBounded b.val) (legalOneO _ (encLegal b.property) (encBounded b.val))))
    · have hh := legalOneO _ (encLegal a.property) (encBounded a.val) q h
      exact lift (trans hh (trans he (D1Above (encBounded b.val) (legalOneO _ (encLegal b.property) (encBounded b.val)))))
    · rcases h with rfl|h
      · exact hs x hx
      · exact trans (x.property.1.2.2.1 q h) (hs x hx)
  have hl : LT (encMax a) (encPad b) := by
    rcases maxWord_mem (BG 0 (encMajor a)) with e|e
    · change encMax a=.zero at e;rw [e]
      have aux : ∀ {a b : Term}, LT a b→LT .zero b := by intro a b h;cases h <;> exact .zero
      exact aux (encMaxLT b)
    · exact all _ e
  exact appendPrincipal_below hc hl (appendPrincipal_lower_letters _ _ _)
#print axioms encSupportLT
#print axioms encCompareLT
end OrdinalAnalysis.HereditaryGoodstein
