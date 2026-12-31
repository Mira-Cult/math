import ParameterFreeReaders.BuchholzIDSourceAxioms
set_option autoImplicit false
-- One fixed normalization list serves different concrete context shapes.
set_option linter.unusedSimpArgs false
namespace ParameterFreeReaders.Buchholz.ID.Candidates.ND
open ParameterFreeReaders.Buchholz.ID.ND (mergeDisj implicationApply universalApply)
variable {B : Bank} {truth : Nat→List Nat→Bool}

def imp (p q : Formula) : Formula := .disj p.neg q
abbrev Derives (B : Bank) (truth : Nat→List Nat→Bool) (Γ : Sequent) (p : Formula) :=
  StandardProof B truth (p::Γ.map Formula.neg)

def hyp {Γ : Sequent} {p : Formula} (h : p∈Γ) : Derives B truth Γ p := by
  apply StandardProof.weaken _ (.identity p)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq ⊢
  rcases hq with rfl|rfl
  · exact Or.inl rfl
  · exact Or.inr (List.mem_map.mpr ⟨p,h,rfl⟩)

def weaken {Γ Δ : Sequent} {p : Formula} (h : Γ.Sub Δ) (d : Derives B truth Γ p) : Derives B truth Δ p := by
  apply StandardProof.weaken _ d
  intro q hq
  simp only [List.mem_cons] at hq ⊢
  rcases hq with rfl|hq
  · exact Or.inl rfl
  · obtain ⟨a,ha,rfl⟩:=List.mem_map.mp hq
    exact Or.inr (List.mem_map.mpr ⟨a,h _ ha,rfl⟩)

def theoremIn {Γ : Sequent} {p : Formula} (d : StandardProof B truth [p]) : Derives B truth Γ p :=
  .weaken (by simp only [Sequent.Sub,List.mem_cons,List.not_mem_nil,or_false,Formula.neg_neg,List.map_cons] <;> grind) d

def impIntro {Γ : Sequent} {p q : Formula} (d : Derives B truth (p::Γ) q) : Derives B truth Γ (imp p q) :=
  mergeDisj _ _ _ d

def impElim {Γ : Sequent} {p q : Formula} (f : Derives B truth Γ (imp p q)) (a : Derives B truth Γ p) : Derives B truth Γ q :=
  implicationApply _ _ _ f a

def andIntro {Γ : Sequent} {p q : Formula} (a : Derives B truth Γ p) (b : Derives B truth Γ q) : Derives B truth Γ (.conj p q) :=
  .conj _ _ _ a b

def andLeft {Γ : Sequent} {p q : Formula} (d : Derives B truth Γ (.conj p q)) : Derives B truth Γ p := by
  apply StandardProof.cut _ (.conj p q)
  · exact .weaken (by simp only [Sequent.Sub,List.mem_cons,List.not_mem_nil,or_false,Formula.neg_neg,List.map_cons] <;> grind) d
  · change StandardProof B truth (.disj p.neg q.neg::p::Γ.map Formula.neg)
    apply StandardProof.disj _ _ _ false
    exact .weaken (by simp only [Sequent.Sub,List.mem_cons,List.not_mem_nil,or_false,Formula.neg_neg,List.map_cons] <;> grind) (.identity p.neg)

def andRight {Γ : Sequent} {p q : Formula} (d : Derives B truth Γ (.conj p q)) : Derives B truth Γ q := by
  apply StandardProof.cut _ (.conj p q)
  · exact .weaken (by simp only [Sequent.Sub,List.mem_cons,List.not_mem_nil,or_false,Formula.neg_neg,List.map_cons] <;> grind) d
  · change StandardProof B truth (.disj p.neg q.neg::q::Γ.map Formula.neg)
    apply StandardProof.disj _ _ _ true
    exact .weaken (by simp only [Sequent.Sub,List.mem_cons,List.not_mem_nil,or_false,Formula.neg_neg,List.map_cons] <;> grind) (.identity q.neg)

def allIntro {Γ : Sequent} {p : Formula}
    (d : Derives B truth (Γ.map (Formula.rename Nat.succ)) p) : Derives B truth Γ (.all p) := by
  apply StandardProof.all _ _
  unfold Derives at d
  simpa only [List.map_map,Function.comp_def,Formula.neg_rename] using d

def allElim {Γ : Sequent} {p : Formula} (t : NTerm) (d : Derives B truth Γ (.all p)) : Derives B truth Γ (p.at t) :=
  universalApply _ _ t d

def existsIntro {Γ : Sequent} {p : Formula} (t : NTerm) (d : Derives B truth Γ (p.at t)) : Derives B truth Γ (.ex p) :=
  .ex _ _ t d

def existsElim {Γ : Sequent} {p q : Formula} (d : Derives B truth Γ (.ex p))
    (e : Derives B truth (p::Γ.map (Formula.rename Nat.succ)) (q.rename Nat.succ)) : Derives B truth Γ q := by
  apply StandardProof.cut _ (.ex p)
  · exact .weaken (by simp only [Sequent.Sub,List.mem_cons,List.not_mem_nil,or_false,Formula.neg_neg,List.map_cons] <;> grind) d
  · change StandardProof B truth (.all p.neg::q::Γ.map Formula.neg)
    apply StandardProof.all _ _
    apply StandardProof.weaken _ e
    intro a ha
    simp only [List.map_cons,List.map_map,List.mem_cons] at ha ⊢
    rcases ha with rfl|rfl|ha
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
    · obtain ⟨z,hz,rfl⟩:=List.mem_map.mp ha
      exact Or.inr (Or.inr (List.mem_map.mpr ⟨z,hz,by simp [Formula.neg_rename]⟩))

def orLeft {Γ : Sequent} {p q : Formula} (d : Derives B truth Γ p) : Derives B truth Γ (.disj p q) :=
  .disj _ _ _ false d

def orRight {Γ : Sequent} {p q : Formula} (d : Derives B truth Γ q) : Derives B truth Γ (.disj p q) :=
  .disj _ _ _ true d

def orElim {Γ : Sequent} {p q r : Formula} (d : Derives B truth Γ (.disj p q))
    (a : Derives B truth (p::Γ) r) (b : Derives B truth (q::Γ) r) : Derives B truth Γ r := by
  apply StandardProof.cut _ (.disj p q)
  · exact .weaken (by simp only [Sequent.Sub,List.mem_cons,List.not_mem_nil,or_false,Formula.neg_neg,List.map_cons] <;> grind) d
  · change StandardProof B truth (.conj p.neg q.neg::r::Γ.map Formula.neg)
    apply StandardProof.conj
    · exact .weaken (by simp only [Sequent.Sub,List.mem_cons,List.not_mem_nil,or_false,Formula.neg_neg,List.map_cons] <;> grind) a
    · exact .weaken (by simp only [Sequent.Sub,List.mem_cons,List.not_mem_nil,or_false,Formula.neg_neg,List.map_cons] <;> grind) b

def contradiction {Γ : Sequent} {p q : Formula} (a : Derives B truth Γ p) (b : Derives B truth Γ p.neg) : Derives B truth Γ q :=
  .cut _ p (.weaken (by simp only [Sequent.Sub,List.mem_cons,List.not_mem_nil,or_false,Formula.neg_neg,List.map_cons] <;> grind) a) (.weaken (by simp only [Sequent.Sub,List.mem_cons,List.not_mem_nil,or_false,Formula.neg_neg,List.map_cons] <;> grind) b)

def negIntro {Γ : Sequent} {p q : Formula} (a : Derives B truth (p::Γ) q) (b : Derives B truth (p::Γ) q.neg) : Derives B truth Γ p.neg := by
  apply StandardProof.cut _ q
  · exact .weaken (by simp only [Sequent.Sub,List.mem_cons,List.not_mem_nil,or_false,Formula.neg_neg,List.map_cons] <;> grind) a
  · exact .weaken (by simp only [Sequent.Sub,List.mem_cons,List.not_mem_nil,or_false,Formula.neg_neg,List.map_cons] <;> grind) b

#print axioms existsElim
#print axioms negIntro
end ParameterFreeReaders.Buchholz.ID.Candidates.ND
