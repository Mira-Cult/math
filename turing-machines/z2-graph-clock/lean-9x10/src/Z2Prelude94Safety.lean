import Z2Prelude94Transport
import Z2DonorSelectedWord

namespace Z2Prelude94Safety
open TMLib.Sparse TMLib.Stream Z2Prelude94Chart Z2Prelude94Transport
open Z2WarmExact Z2CanonicalCut Z2Prelude93DonorAdmission

def SafeLeg (c : Config) (n : Nat) : Prop :=
  ∀ j<n, SafeEdge (sys93.advance c j)

theorem safeComp {c d : Config} {m n : Nat} {w : List Nat}
    (leg : Leg raw93 c m d w) (A : SafeLeg c m) (B : SafeLeg d n) :
    SafeLeg c (m+n) := by
  intro j hj
  by_cases lt : j<m
  · exact A j lt
  · have eq : m+(j-m)=j := by omega
    rw [←eq,WordEventSystem.advance_add]
    have close : sys93.advance c m=d := leg.1
    rw [close]
    exact B _ (by omega)

theorem safeNotQ1 {c : Config} (ne : c.state≠1) : SafeEdge c := by
  intro h
  have : c.state=1 ∧ c.tape c.head=27 := by simpa [phase] using h
  exact (ne this.1).elim

theorem safeNot27 {c : Config} (ne : c.tape c.head≠27) : SafeEdge c := by
  intro h
  have : c.state=1 ∧ c.tape c.head=27 := by simpa [phase] using h
  exact (ne this.2).elim

theorem safeAuthor {c : Config} (right : c.tape (c.head+1)=1 ∨ c.tape (c.head+1)=2) :
    SafeEdge c := fun _ => right

theorem donorHeadSafe {t pre q : Int→Nat} {a : Nat→Int} {j i w : Nat} {d o : Int}
    (g : NonWarmCut t a w i d)
    (e : Entry t pre q a j i d o) :
    q (a j+1)=1 ∨ q (a j+1)=2 := by
  by_cases z : j=0
  · subst j
    left
    simpa [g.layout.root,g.layout.first] using e.strictHeading 1 (by decide) (by have := g.nonWarm; omega)
  · right
    have jl := e.pivotIndex
    obtain ⟨n,x⟩ := g.layout.firstX j (by omega) (by have := g.index; omega)
    rw [e.pivot _ (by omega) n,x]
    simp

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2500000 in
theorem exactColdGate : SafeLeg (Config.blank 22) 35 := by
  have all : ∀ j : Fin 35, SafeEdge (sys93.advance (Config.blank 22) j) := by
    unfold SafeEdge; decide
  intro j hj
  exact all ⟨j,hj⟩

end Z2Prelude94Safety
#print axioms Z2Prelude94Safety.donorHeadSafe
#print axioms Z2Prelude94Safety.exactColdGate
