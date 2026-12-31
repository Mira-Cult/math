import OrdinalAnalysisAdaptersBuchholzPi11Proof436.TemplateGraphDerives
import OrdinalAnalysisAdaptersBuchholzPRA436.BuchholzTagPRA
import L2Logic.PRGraphCompose

/-! Exact bridge between the source packed PRA term and the original
finite-ID tag compiler, reusing literal graph composition. -/
set_option autoImplicit false
set_option warningAsError true
namespace ParameterFreeReaders.ObjectID.Named
open ParameterFreeReaders.ObjectID.PRAModel
open ParameterFreeReaders.ObjectID
open L2Logic.ACA0.Context
open L2Logic.L2
open Aperture.Bridge Aperture.Code
open Aperture.PRA (push)
open Aperture.PRA.Object (Tm Fm)
variable {T : F→Prop} {Γ : List F}

theorem litTmGraph (ρ : Nat→NTerm) (n : Nat) : D T Γ (termGraph (litTm n) ρ (.num n)) := by
  induction n with
  | zero=>exact termZeroGraph ρ
  | succ n ih=>exact termSuccGraph ρ (litTm n) (.num n) ih

theorem graphPairValues {k : Nat} (p q : PR k) (ts : Fin k→NTerm) (u v out : NTerm)
    (dp : D T Γ (graph p ts u)) (dq : D T Γ (graph q ts v)) :
    D T Γ (graph (pair p q) ts out) ↔ D T Γ (graph pairPR (push u (push v Fin.elim0)) out) := by
  have e : composeInputs pairPR (push p (push q Fin.elim0))=pair p q:=by
    simp [pairPR,pair,Aperture.Code.add,one,two,composeInputs]
    funext i
    refine Fin.cases ?_ (fun j=>?_) i
    · rfl
    · simp only [Fin.cases_succ,composeInputs]
      congr 1
      funext h
      congr 1
      funext j
      refine Fin.cases ?_ (fun z=>?_) j
      · rfl
      · rfl
  rw [← e]
  exact graphComposeInputs pairPR (push p (push q Fin.elim0)) ts (push u (push v Fin.elim0)) out
    (fun i=>Fin.cases dp (fun j=>Fin.cases dq (fun z=>Fin.elim0 z) j) i)

theorem incGraphValue {k : Nat} (p : PR k) (ts : Fin k→NTerm) (a out : NTerm)
    (d : D T Γ (graph p ts a)) :
    D T Γ (graph (inc p) ts out) ↔ D T Γ (.eq (.succ a) out) :=
  graphCompValues .succ (fun _=>p) ts (fun _=>a) out (fun _=>d)

theorem packTmGraphEquiv {k : Nat} (js : List (Fin k)) (args : Fin k→Tm)
    (ρ : Nat→NTerm) (ts : Fin k→NTerm) (out : NTerm)
    (ds : ∀ i,D T Γ (termGraph (args i) ρ (ts i))) :
    D T Γ (graph (packArgs js) ts out) ↔ D T Γ (termGraph (packTm (js.map args)) ρ out) := by
  induction js generalizing Γ out with
  | nil =>
    change D T Γ (.eq .zero out) ↔ D T Γ (termGraph Tm.zero ρ out)
    exact ⟨fun e=>termEqOutput Tm.zero ρ e (termZeroGraph ρ),
      fun d=>termFunctional Tm.zero ρ .zero out Γ (termZeroGraph ρ) d⟩
  | cons j js ih =>
    let tail:=packArgs js
    let tailTm:=packTm (js.map args)
    let p:=pair (.proj j) tail
    let pairTm:=Tm.two pairPR (args j) tailTm
    change D T Γ (graph (inc p) ts out) ↔ D T Γ (termGraph pairTm.succ ρ out)
    constructor
    · intro d
      apply withGraphValue tail ts _
        []
      intro u _ du
      let Δ:=Γ++[graph tail ts (.var u)]
      have ext : ∀ q∈Γ,q∈Δ:=fun q h=>List.mem_append_left _ h
      have dt : D T Δ (termGraph tailTm ρ (.var u)):=(ih (.var u) (fun i=>weaken (ds i) ext)).mp du
      apply withGraphValue p ts _ []
      intro v _ dv
      let Φ:=Δ++[graph p ts (.var v)]
      have ext' : ∀ q∈Δ,q∈Φ:=fun q h=>List.mem_append_left _ h
      have dt' := weaken dt ext'
      have dp := (graphPairValues (.proj j) tail ts (ts j) (.var u) (.var v)
        (eqRefl (T:=T) (Γ:=Φ) (ts j)) (weaken du ext')).mp dv
      have dr : D T Φ (termGraph pairTm ρ (.var v)) := termOpIntro pairPR
        (push (args j) (push tailTm Fin.elim0)) ρ (push (ts j) (push (.var u) Fin.elim0)) (.var v)
        (fun i=>Fin.cases (weaken (ds j) (fun q h=>ext' q (ext q h)))
          (fun i=>Fin.cases dt' (fun z=>Fin.elim0 z) i) i) dp
      have eq := (incGraphValue p ts (.var v) out dv).mp (weaken d (fun q h=>ext' q (ext q h)))
      exact termEqOutput pairTm.succ ρ eq (termSuccGraph ρ pairTm (.var v) dr)
    · intro d
      apply withGraphValue tail ts _ []
      intro u _ du
      let Δ:=Γ++[graph tail ts (.var u)]
      have ext : ∀ q∈Γ,q∈Δ:=fun q h=>List.mem_append_left _ h
      have dt : D T Δ (termGraph tailTm ρ (.var u)):=(ih (.var u) (fun i=>weaken (ds i) ext)).mp du
      apply withGraphValue p ts _ []
      intro v _ dv
      let Φ:=Δ++[graph p ts (.var v)]
      have ext' : ∀ q∈Δ,q∈Φ:=fun q h=>List.mem_append_left _ h
      have dt' := weaken dt ext'
      have dp := (graphPairValues (.proj j) tail ts (ts j) (.var u) (.var v)
        (eqRefl (T:=T) (Γ:=Φ) (ts j)) (weaken du ext')).mp dv
      have dr : D T Φ (termGraph pairTm ρ (.var v)) := termOpIntro pairPR
        (push (args j) (push tailTm Fin.elim0)) ρ (push (ts j) (push (.var u) Fin.elim0)) (.var v)
        (fun i=>Fin.cases (weaken (ds j) (fun q h=>ext' q (ext q h)))
          (fun i=>Fin.cases dt' (fun z=>Fin.elim0 z) i) i) dp
      have eq := termFunctional pairTm.succ ρ (.succ (.var v)) out Φ
        (termSuccGraph ρ pairTm (.var v) dr) (weaken d (fun q h=>ext' q (ext q h)))
      exact (incGraphValue p ts (.var v) out dv).mpr eq

theorem tagGraphReadback {k : Nat} (h : Fin k) (js : List (Fin k)) (tag : Nat)
    (args : Fin k→Tm) (ρ : Nat→NTerm) (ts : Fin k→NTerm)
    (head : ts h=.num tag) (ds : ∀ i,D T Γ (termGraph (args i) ρ (ts i))) :
    D T Γ (L2Logic.ACA0.Context.translate ρ (tagFm tag (js.map args))) ↔
      D T Γ (graph (two (extendedCheckPR prefixOtherPR) (.proj h) (packArgs js)) ts (.num 1)) := by
  let p:=packArgs js
  let f:=extendedCheckPR prefixOtherPR
  let prog:=two f (.proj h) p
  let Q:=graph prog ts (.num 1)
  let P:=L2Logic.ACA0.Context.translate ρ (tagFm tag (js.map args))
  change D T Γ P ↔ D T Γ Q
  have pack (y : Nat) :
      D T (Γ++[graph p ts (.var y)]) P ↔ D T (Γ++[graph p ts (.var y)]) Q := by
    let Δ:=Γ++[graph p ts (.var y)]
    have ext : ∀ q∈Γ,q∈Δ:=fun q h=>List.mem_append_left _ h
    have dp : D T Δ (graph p ts (.var y)):=hyp (by simp [Δ])
    have dTm := (packTmGraphEquiv js args ρ ts (.var y) (fun i=>weaken (ds i) ext)).mp dp
    have ht : D T Δ (termGraph (litTm tag) ρ (ts h)):=by rw [head]; exact litTmGraph ρ tag
    let vs:=push (litTm tag) (push (packTm (js.map args)) Fin.elim0)
    let us:=push (ts h) (push (.var y) Fin.elim0)
    have vals : ∀ i,D T Δ (termGraph (vs i) ρ (us i)) := by
      intro i; refine Fin.cases ht (fun j=>Fin.cases dTm (fun z=>Fin.elim0 z) j) i
    have out : D T Δ (termGraph Tm.zero.succ ρ (.num 1)):=litTmGraph ρ 1
    have a : D T Δ P ↔ D T Δ (graph f us (.num 1)) :=
      translateOpEqValues f vs Tm.zero.succ ρ us (.num 1) vals out
    have bs : ∀ i,D T Δ (graph (Fin.cases (PR.proj h) (fun _=>p) i) ts (us i)) := by
      intro i; refine Fin.cases (eqRefl _) (fun j=>?_) i
      refine Fin.cases dp (fun z=>Fin.elim0 z) j
    have b : D T Δ Q ↔ D T Δ (graph f us (.num 1)) :=
      graphCompValues f (Fin.cases (.proj h) (fun _=>p)) ts us (.num 1) bs
    exact a.trans b.symm
  constructor
  · intro d
    apply withGraphValue p ts Q []
    intro y _ _
    exact (pack y).mp (weaken d (fun q h=>List.mem_append_left _ h))
  · intro d
    apply withGraphValue p ts P []
    intro y _ _
    exact (pack y).mpr (weaken d (fun q h=>List.mem_append_left _ h))

#print axioms tagGraphReadback
#print axioms packTmGraphEquiv
end ParameterFreeReaders.ObjectID.Named
