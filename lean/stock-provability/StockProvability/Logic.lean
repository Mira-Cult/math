import ArithmeticSemantics.Diagram.Semantics

/-! The propositional part of Gödel II in the literal source calculus.
This separates syntactic diagonalization and arithmetized derivability
conditions from the already verified controlled-clock consistency bridge.
-/
namespace StockProvability.Logic
open Z3Source Z3Source.Diagram
noncomputable section

structure Sentence (k : Nat) where
  form : Fm
  closed : form.wf (Ctx.empty k)=true

def Prov {k : Nat} (a : Sentence k) : Prop :=
  ∃ p : Pf, infer (Ctx.empty k) p = some ⟨[],[a.form]⟩

def implies {k : Nat} (a b : Sentence k) : Sentence k :=
  ⟨.imp a.form b.form,by simp [Fm.wf,a.closed,b.closed]⟩

local infixr:55 " ⟹ " => implies

theorem provTruth {k : Nat} {a : Sentence k} (h : Prov a) (M : Henkin k) :
    M.truth a.form := (iffHenkin a.closed).mp h M

theorem truthProv {k : Nat} {a : Sentence k} (h : ∀ M : Henkin k, M.truth a.form) :
    Prov a := (iffHenkin a.closed).mpr h

theorem implicationTruth {k : Nat} (M : Henkin k) (a b : Sentence k) :
    M.truth (a ⟹ b).form ↔ (M.truth a.form → M.truth b.form) :=
  Says.arr (Says.same _) (Says.same _) ⟨Ctx.empty k,by simp [Ctx.empty],(a ⟹ b).closed⟩

theorem mp {k : Nat} {a b : Sentence k} (ha : Prov a) (hab : Prov (a ⟹ b)) :
    Prov b := truthProv fun M =>
      (implicationTruth M a b).mp (provTruth hab M) (provTruth ha M)

theorem trans {k : Nat} {a b c : Sentence k} (ab : Prov (a ⟹ b))
    (bc : Prov (b ⟹ c)) : Prov (a ⟹ c) := by
  apply truthProv
  intro M
  exact (implicationTruth M a c).mpr fun h =>
    (implicationTruth M b c).mp (provTruth bc M)
      ((implicationTruth M a b).mp (provTruth ab M) h)

theorem common {k : Nat} {a b c : Sentence k} (ab : Prov (a ⟹ b))
    (abc : Prov (a ⟹ b ⟹ c)) : Prov (a ⟹ c) := by
  apply truthProv
  intro M
  exact (implicationTruth M a c).mpr fun h =>
    (implicationTruth M b c).mp
      ((implicationTruth M a (b ⟹ c)).mp (provTruth abc M) h)
      ((implicationTruth M a b).mp (provTruth ab M) h)

structure Derivability {k : Nat} (box : Sentence k → Sentence k) (bot : Sentence k) :
    Prop where
  necessitate : ∀ a, Prov a → Prov (box a)
  distribution : ∀ a b, Prov (box (a ⟹ b) ⟹ box a ⟹ box b)
  introspect : ∀ a, Prov (box a ⟹ box (box a))
  diagonal : ∃ G, Prov (G ⟹ box G ⟹ bot) ∧ Prov ((box G ⟹ bot) ⟹ G)

theorem second {k : Nat} {box : Sentence k → Sentence k} {bot : Sentence k}
    (D : Derivability box bot) (consistent : ¬Prov bot) (C : Sentence k)
    (means : Prov (C ⟹ box bot ⟹ bot)) : ¬Prov C := by
  obtain ⟨G,hG,hfix⟩ := D.diagonal
  have a : Prov (box G ⟹ box (box G ⟹ bot)) :=
    mp (D.necessitate _ hG) (D.distribution _ _)
  have b : Prov (box G ⟹ box (box G) ⟹ box bot) :=
    trans a (D.distribution _ _)
  have c : Prov (box G ⟹ box bot) := common (D.introspect G) b
  intro hc
  have d : Prov (box G ⟹ bot) := trans c (mp hc means)
  exact consistent (mp (D.necessitate G (mp d hfix)) d)

#print axioms second
end
end StockProvability.Logic
