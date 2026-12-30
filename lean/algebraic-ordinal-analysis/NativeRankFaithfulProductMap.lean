import GradedClocks.Internal.ApertureRank
namespace NativeRankFaithfulProductMap
set_option maxHeartbeats 120000
/-- A product clock uses its identity class as the terminal
    actor. Every right operand is legal at a nonterminal actor. -/
def Step {A : Type} (mul : A→A→A) (stop : A) (p q : A) :=
  q≠stop ∧ ∃ a,mul q a=p

def Covers {A : Type} (mul : A→A→A) (stop : A) (q : A) : Aperture.Tree Nat→Prop
  | .leaf=>True
  | .node f=>∀ i,∃ p,Step mul stop p q∧Covers mul stop p (f i)

/-- This is the right criterion for a rank-faithful quotient,
    weaker than faithful representation of every algebra element.
    Surjectivity lifts all possible right operands; the terminal
    class has no active elements in its preimage. -/
theorem productMapCovers {A D : Type} (mA : A→A→A) (mD : D→D→D)
    (sA : A) (sD : D) (h : A→D) (surj : Function.Surjective h)
    (mul : ∀ a b,h (mA a b)=mD (h a) (h b))
    (stop : ∀ a,h a=sD↔a=sA) (T : Aperture.Tree Nat) :
    ∀ q,Covers mA sA q T↔Covers mD sD (h q) T := by
  induction T with
  | leaf=>intro q;exact Iff.rfl
  | node f ih=>
    intro q
    constructor
    · intro c i
      obtain ⟨p,⟨active,a,e⟩,child⟩:=c i
      exact ⟨h p,⟨fun z=>active ((stop q).mp z),h a,(mul q a).symm.trans (congrArg h e)⟩,(ih i p).mp child⟩
    · intro c i
      obtain ⟨d,⟨active,b,e⟩,child⟩:=c i
      obtain ⟨a,aEq⟩:=surj b
      have eq:h (mA q a)=d:=by rw [mul,aEq,e]
      exact ⟨mA q a,⟨fun z=>active ((stop q).mpr z),a,rfl⟩,(ih i _).mpr (eq.symm ▸ child)⟩

#print axioms productMapCovers
end NativeRankFaithfulProductMap
