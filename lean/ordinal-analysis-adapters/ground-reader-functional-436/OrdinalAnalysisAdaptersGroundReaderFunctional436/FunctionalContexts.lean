import OrdinalAnalysisAdaptersGroundReaderFunctional436.FunctionalConditional
/-! Ordered contexts for the Dialectica proof compiler. Counterexample
contraction is performed independently at each source formula, preserving
the actual witness tuple. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace Ground.Elementary.Functional
open L2Logic.L2

@[reducible] def contextWitness : List Form→List Ty
  | []=>[]
  | p::ps=>(shape p).witness++contextWitness ps
@[reducible] def contextCounter : List Form→List Ty
  | []=>[]
  | p::ps=>(shape p).counter++contextCounter ps

def contextHolds (e : DEnvS) : (ps : List Form)→
    Values (contextWitness ps)→Values (contextCounter ps)→Prop
  | [],_,_=>True
  | p::ps,w,c=>
    let x:=Values.split (shape p).witness w
    let y:=Values.split (shape p).counter c
    holds e p x.1 y.1 ∧ contextHolds e ps x.2 y.2

def contextSelect {Γ : List Ty} (e : Env Γ) : (ps : List Form)→
    Pack Γ (contextWitness ps)→Pack Γ (contextCounter ps)→Pack Γ (contextCounter ps)→
      Pack Γ (contextCounter ps)
  | [],_,_,_=>.nil
  | p::ps,w,a,b=>
    let x:=Pack.split (shape p).witness w
    let y:=Pack.split (shape p).counter a
    let z:=Pack.split (shape p).counter b
    (selectCounter e p x.1 y.1 z.1).append (contextSelect e ps x.2 y.2 z.2)

theorem contextSelectExact {Γ : List Ty} (e : Env Γ)
    (ps : List Form) (w : Pack Γ (contextWitness ps))
    (a b : Pack Γ (contextCounter ps)) (f : Nat→Nat) (ρ : DEnv Γ) :
    contextHolds (e.den f ρ) ps (w.den f ρ) ((contextSelect e ps w a b).den f ρ) ↔
      contextHolds (e.den f ρ) ps (w.den f ρ) (a.den f ρ) ∧
      contextHolds (e.den f ρ) ps (w.den f ρ) (b.den f ρ) := by
  induction ps with
  | nil=>simp [contextHolds]
  | cons p ps ih=>
    simp only [contextWitness,contextCounter] at w a b
    simp only [contextSelect,Pack.den_append,contextHolds,Values.split_append]
    have x:=Pack.den_split (shape p).witness f ρ w
    have y:=Pack.den_split (shape p).counter f ρ a
    have z:=Pack.den_split (shape p).counter f ρ b
    have x1 : (Pack.split (shape p).witness w).1.den f ρ=(Values.split (shape p).witness (w.den f ρ)).1 := congrArg Prod.fst x
    rw [← x1]
    rw [← show (Pack.split (shape p).witness w).2.den f ρ=(Values.split (shape p).witness (w.den f ρ)).2 from congrArg Prod.snd x]
    rw [← show (Pack.split (shape p).counter a).1.den f ρ=(Values.split (shape p).counter (a.den f ρ)).1 from congrArg Prod.fst y]
    rw [← show (Pack.split (shape p).counter a).2.den f ρ=(Values.split (shape p).counter (a.den f ρ)).2 from congrArg Prod.snd y]
    rw [← show (Pack.split (shape p).counter b).1.den f ρ=(Values.split (shape p).counter (b.den f ρ)).1 from congrArg Prod.fst z]
    rw [← show (Pack.split (shape p).counter b).2.den f ρ=(Values.split (shape p).counter (b.den f ρ)).2 from congrArg Prod.snd z]
    rw [selectCounterExact,ih]
    constructor
    · rintro ⟨⟨ha,hb⟩,⟨ca,cb⟩⟩
      exact ⟨⟨ha,ca⟩,⟨hb,cb⟩⟩
    · rintro ⟨⟨ha,ca⟩,⟨hb,cb⟩⟩
      exact ⟨⟨ha,hb⟩,⟨ca,cb⟩⟩

theorem contextHolds_cons (e : DEnvS) (p : Form) (ps : List Form)
    (x : Values (shape p).witness) (w : Values (contextWitness ps))
    (y : Values (shape p).counter) (c : Values (contextCounter ps)) :
    contextHolds e (p::ps) (x.append w) (y.append c) ↔
      holds e p x y ∧ contextHolds e ps w c := by
  simp [contextHolds,Values.split_append]

#print axioms contextSelect
#print axioms contextSelectExact
end Ground.Elementary.Functional
