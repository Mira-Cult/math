import PRAL2Bridge.PRAFormulaRules

/-! The literal original PRA defining equations interpreted into ordinary
PA beta-graph formulas, including the two original recursion clauses. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.ACA0.Context
open L2Logic.L2 PALogic.Spec.PA PALogic.PAControls PALogic.PRRepresentation Aperture.Bridge LogicCommon.Hilbert PALogic.Spec.TraceEncoding
open Aperture.PRA.Object (Tm Fm)
open Aperture.PRA (push)
variable {T : L2.Form→Prop} {Γ : List L2.Form}

theorem botElimGraph {p : L2.Form} (d : D T Γ .bot) : D T Γ p :=
  (under T Γ).mp ((under T Γ).mp ((under T Γ).ex_falso (.eq .zero .zero) p) d) (eqRefl _)

theorem nzRule (ρ : Nat→Term) (t : Tm) :
    D T Γ (translate ρ (Fm.eq t.succ .zero).neg) := by
  change D T Γ (.imp (translate ρ (.eq t.succ .zero)) .bot)
  apply introImp
  let Δ:=Γ++[translate ρ (.eq t.succ .zero)]
  have eq : D T Δ (translate ρ (.eq t.succ .zero)):=hyp (by simp [Δ])
  apply withTermValue t ρ .bot []
  intro y _ h
  let Φ:=Δ++[termGraph t ρ (.var y)]
  have e := eqElim t.succ Tm.zero ρ (.succ (.var y)) .zero
    (weaken eq (fun f h=>List.mem_append_left _ h)) (termSuccGraph ρ t (.var y) h) (termZeroGraph ρ)
  exact (under T Φ).mp ((under T Φ).mp ((under T Φ).ex_falso (.eq (.succ (.var y)) .zero) .bot)
    (lift (.ax (.pa1 (.var y))))) e

theorem injRule (ρ : Nat→Term) (t u : Tm) (d : D T Γ (translate ρ (.eq t.succ u.succ))) :
    D T Γ (translate ρ (.eq t u)) := by
  apply withTermValue t ρ _ []
  intro y _ a
  apply withTermValue u ρ _ []
  intro z _ b
  let Φ:=Γ++[termGraph t ρ (.var y)]++[termGraph u ρ (.var z)]
  have e := eqElim t.succ u.succ ρ (.succ (.var y)) (.succ (.var z))
    (weaken d (fun p h=>List.mem_append_left _ (List.mem_append_left _ h)))
    (termSuccGraph ρ t (.var y) (weaken a (fun p h=>List.mem_append_left _ h)))
    (termSuccGraph ρ u (.var z) b)
  exact eqIntro t u ρ (.var y) (.var z) (weaken a (fun p h=>List.mem_append_left _ h)) b (succInject e)

theorem zeroRule {k : Nat} (ρ : Nat→Term) (v : Fin k→Tm) :
    D T Γ (translate ρ (.eq (.op .zero v) .zero)) := by
  apply withTermValues v ρ _
  intro Δ zs _ ds
  exact eqIntro (.op .zero v) Tm.zero ρ .zero .zero (termOpIntro .zero v ρ zs .zero ds (eqRefl _))
    (termZeroGraph ρ) (eqRefl _)

theorem projRule {k : Nat} (ρ : Nat→Term) (v : Fin k→Tm) (i : Fin k) :
    D T Γ (translate ρ (.eq (.op (.proj i) v) (v i))) := by
  apply withTermValues v ρ _
  intro Δ zs _ ds
  exact eqIntro (.op (.proj i) v) (v i) ρ (zs i) (zs i)
    (termOpIntro (.proj i) v ρ zs (zs i) ds (eqRefl _)) (ds i) (eqRefl _)

theorem compRule {k m : Nat} (ρ : Nat→Term) (v : Fin k→Tm) (f : PR m) (g : Fin m→PR k) :
    D T Γ (translate ρ (.eq (.op (.comp f g) v) (.op f (fun i=>.op (g i) v)))) := by
  apply withTermValues v ρ _
  intro Δ zs _ ds
  apply withGraphValue (.comp f g) zs _ []
  intro y _ d
  let Φ:=Δ++[graph (.comp f g) zs (.var y)]
  apply withComposition f g zs (.var y) d _ []
  intro lo ws _ _ es result
  have ext : ∀ p∈Δ,p∈Φ++[ofPA (.and (conjList (List.ofFn fun j=>compile (g j) zs (ws j))) (compile f ws (.var y)))]:=
    fun p h=>List.mem_append_left _ (List.mem_append_left _ h)
  have a := termOpIntro (.comp f g) v ρ zs (.var y) (fun i=>weaken (ds i) ext)
    (weaken d (fun p h=>List.mem_append_left _ h))
  have b := termOpIntro f (fun i=>.op (g i) v) ρ ws (.var y)
    (fun i=>termOpIntro (g i) v ρ zs (ws i) (fun j=>weaken (ds j) ext) (es i)) result
  exact eqIntro (.op (.comp f g) v) (.op f (fun i=>.op (g i) v)) ρ (.var y) (.var y) a b (eqRefl _)

theorem recZeroRule {k : Nat} (ρ : Nat→Term) (v : Fin k→Tm) (b : PR k) (r : PR (k+2)) :
    D T Γ (translate ρ (.eq (.op (.recN b r) (push .zero v)) (.op b v))) := by
  apply withTermValues v ρ _
  intro Δ zs _ ds
  apply withGraphValue b zs _ []
  intro y _ d
  have args : ∀ i,D T (Δ++[graph b zs (.var y)]) (termGraph (push Tm.zero v i) ρ (push Term.zero zs i)) := by
    intro i
    refine Fin.cases ?_ (fun j=>?_) i
    · exact termZeroGraph ρ
    · exact weaken (ds j) (fun p h=>List.mem_append_left _ h)
  have a := termOpIntro (.recN b r) (push Tm.zero v) ρ (push Term.zero zs) (.var y) args (graphRecZeroIntro b r zs (.var y) d)
  have c := termOpIntro b v ρ zs (.var y) (fun i=>weaken (ds i) (fun p h=>List.mem_append_left _ h)) d
  exact eqIntro (.op (.recN b r) (push Tm.zero v)) (.op b v) ρ (.var y) (.var y) a c (eqRefl _)

theorem recSuccRule {k : Nat} (ρ : Nat→Term) (t : Tm) (v : Fin k→Tm) (b : PR k) (r : PR (k+2)) :
    D T Γ (translate ρ (.eq (.op (.recN b r) (push t.succ v))
      (.op r (push (.op (.recN b r) (push t v)) (push t v))))) := by
  apply withTermValues v ρ _
  intro Δ zs _ ds
  apply withTermValue t ρ _ []
  intro n _ nt
  let Φ:=Δ++[termGraph t ρ (.var n)]
  apply withGraphValue (.recN b r) (push (.succ (.var n)) zs) _ []
  intro y _ d
  let Ψ:=Φ++[graph (.recN b r) (push (.succ (.var n)) zs) (.var y)]
  apply withRecSucc (Γ:=Ψ) b r zs (.var n) (.var y) d _ []
  intro Ω w _ ext prev step
  have extΦ : ∀ f∈Φ,f∈Ω:=fun f h=>ext f (List.mem_append_left _ h)
  have extΔ : ∀ f∈Δ,f∈Ω:=fun f h=>extΦ f (List.mem_append_left _ h)
  have vds i:=weaken (ds i) extΔ
  have vt:=weaken nt extΦ
  have vts:=termSuccGraph ρ t (.var n) vt
  have args : ∀ i,D T Ω (termGraph (push t v i) ρ (push (.var n) zs i)):=by
    intro i; refine Fin.cases vt (fun j=>vds j) i
  have argsS : ∀ i,D T Ω (termGraph (push t.succ v i) ρ (push (.succ (.var n)) zs i)):=by
    intro i; refine Fin.cases vts (fun j=>vds j) i
  have left := termOpIntro (.recN b r) (push t.succ v) ρ (push (.succ (.var n)) zs) (.var y) argsS (weaken d ext)
  have old := termOpIntro (.recN b r) (push t v) ρ (push (.var n) zs) (.var w) args prev
  have rightArgs : ∀ i,D T Ω (termGraph (push (.op (.recN b r) (push t v)) (push t v) i) ρ
      (push (.var w) (push (.var n) zs) i)):=by
    intro i; refine Fin.cases old (fun j=>args j) i
  have right := termOpIntro r (push (.op (.recN b r) (push t v)) (push t v)) ρ (push (.var w) (push (.var n) zs)) (.var y) rightArgs step
  exact eqIntro _ _ ρ (.var y) (.var y) left right (eqRefl _)

#print axioms recSuccRule
#print axioms compRule
#print axioms injRule
end L2Logic.ACA0.Context
