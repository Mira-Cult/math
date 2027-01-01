import OrdinalAnalysisAdaptersClosedOpeningReader436.OpenProgressEquality
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID

namespace Formula
def mapSymbols (f : Nat→Nat) : Formula→Formula
  | .arith s args b=>.arith (f s) args b
  | .row i t b=>.row i t b
  | .conj a b=>.conj (mapSymbols f a) (mapSymbols f b)
  | .disj a b=>.disj (mapSymbols f a) (mapSymbols f b)
  | .all a=>.all (mapSymbols f a)
  | .ex a=>.ex (mapSymbols f a)
@[simp] theorem mapSymbolsNeg (p : Formula) (f : Nat→Nat) :
    p.neg.mapSymbols f=(p.mapSymbols f).neg := by
  induction p <;> simp [Formula.neg,mapSymbols, *]
@[simp] theorem mapSymbolsSubst (p : Formula) (f : Nat→Nat) (g : Nat→NTerm) :
    (p.subst g).mapSymbols f=(p.mapSymbols f).subst g := by
  induction p generalizing g <;> simp [Formula.subst,mapSymbols, *]
@[simp] theorem mapSymbolsRename (p : Formula) (f g : Nat→Nat) :
    (p.rename g).mapSymbols f=(p.mapSymbols f).rename g := by
  induction p generalizing g <;> simp [Formula.rename,mapSymbols, *]
@[simp] theorem mapSymbolsRank (p : Formula) (f : Nat→Nat) :
    (p.mapSymbols f).rank=p.rank := by
  induction p <;> simp [Formula.rank,mapSymbols, *]
@[simp] theorem mapSymbolsAt (p : Formula) (f : Nat→Nat) (t : NTerm) :
    (p.at t).mapSymbols f=(p.mapSymbols f).at t := by
  simp [Formula.at]
@[simp] theorem mapSymbolsInd (p : Formula) (f : Nat→Nat) :
    p.inductionFailure.mapSymbols f=(p.mapSymbols f).inductionFailure := by
  simp [Formula.inductionFailure,mapSymbols,Formula.shiftParams]
end Formula

def emptyBank : Bank := ⟨[],by simp⟩

theorem mapArithmeticLiteral (f : Nat→Nat) (p : Formula) (h : p.arithmeticLiteral) :
    (p.mapSymbols f).arithmeticLiteral := by cases p <;> cases h; trivial

/-- A row-free ordinary proof can be uniformly reinterpreted in a larger
bank through a literal arithmetic symbol translation. In particular all
odd external predicate symbols can be kept apart from the actual PR graph
symbols. No new proof is chosen separately at different valuations. -/
def StandardProof.relabelParametric {V : Type} {base : Nat→List Nat→Bool}
    {B : Bank} {truth : V→Nat→List Nat→Bool}
    (f : Nat→Nat) (h : ∀ v s args,truth v (f s) args=base s args) :
    {Γ : Sequent} → StandardProof emptyBank base Γ →
      ParametricProof B truth (Γ.map (Formula.mapSymbols f))
  | _, .identity A => by
    simpa only [List.map_cons,List.map_nil,Formula.mapSymbolsNeg] using
      (ParametricProof.identity (B:=B) (truth:=truth) (A.mapSymbols f))
  | _, .arithmetic s args b ha => by
    exact .arithmetic (f s) args b (fun v env=>(h v s _).trans (ha env))
  | _, .arithmeticClause Γ hall hv => .arithmeticClause _ (by
      intro p hp
      obtain ⟨q,hq,rfl⟩:=List.mem_map.mp hp
      exact mapArithmeticLiteral f q (hall q hq)) (by
      intro v env
      obtain ⟨s,args,b,hm,he⟩:=hv env
      exact ⟨f s,args,b,List.mem_map.mpr ⟨_,hm,rfl⟩,(h v s _).trans he⟩)
  | _, .openAxiom Γ hall hv => .openAxiom _ (by
      intro p hp
      obtain ⟨q,hq,rfl⟩:=List.mem_map.mp hp
      simpa using hall q hq) (by
      intro v env
      rcases hv env with hc|⟨s,args,b,hm,he⟩
      · apply Or.inl
        obtain ⟨A,ha,hn,hr⟩:=hc
        have e : (Γ.map (Formula.mapSymbols f)).map (Formula.subst (groundSub env)) =
            (Γ.map (Formula.subst (groundSub env))).map (Formula.mapSymbols f) := by
          simp only [List.map_map]
          apply List.map_congr_left
          intro p hp
          exact (Formula.mapSymbolsSubst p f _).symm
        rw [e]
        refine ⟨A.mapSymbols f,List.mem_map.mpr ⟨A,ha,rfl⟩,?_,by simpa using hr⟩
        rw [←Formula.mapSymbolsNeg]
        exact List.mem_map.mpr ⟨A.neg,hn,rfl⟩
      · exact Or.inr ⟨f s,args,b,List.mem_map.mpr ⟨_,hm,rfl⟩,(h v s _).trans he⟩)
  | _, .weaken hs d => .weaken (Sequent.map_sub _ _ _ hs) (relabelParametric f h d)
  | _, .conj Γ A D x y => .conj _ _ _ (relabelParametric f h x) (relabelParametric f h y)
  | _, .disj Γ A D right d => by
    apply ParametricProof.disj (right:=right)
    have q := relabelParametric (B:=B) f h d
    cases right <;> exact q
  | _, .all Γ A d => by
    apply ParametricProof.all
    have q := relabelParametric (B:=B) f h d
    have e : (Γ.map (Formula.rename Nat.succ)).map (Formula.mapSymbols f) =
        (Γ.map (Formula.mapSymbols f)).map (Formula.rename Nat.succ) := by
      simp only [List.map_map]
      apply List.map_congr_left
      intro p hp
      exact Formula.mapSymbolsRename p f _
    simp only [List.map_cons,e] at q
    exact q
  | _, .ex Γ A t d => by
    apply ParametricProof.ex (t:=t)
    simpa only [List.map_cons,Formula.mapSymbolsAt] using relabelParametric f h d
  | _, .cut Γ C x y => by
    apply ParametricProof.cut (C:=C.mapSymbols f)
    · exact relabelParametric f h x
    · simpa only [List.map_cons,Formula.mapSymbolsNeg] using relabelParametric f h y
  | _, .closure Γ i t hi d => False.elim (by simp [emptyBank] at hi)
  | _, .ind F t => by
    simpa only [List.map_cons,List.map_nil,Formula.mapSymbolsNeg,Formula.mapSymbolsAt,Formula.mapSymbolsInd] using
      (ParametricProof.ind (B:=B) (truth:=truth) (F.mapSymbols f) t)
  | _, .least i F t hi => False.elim (by simp [emptyBank] at hi)

#print axioms StandardProof.relabelParametric
end ParameterFreeReaders.Buchholz.ID
