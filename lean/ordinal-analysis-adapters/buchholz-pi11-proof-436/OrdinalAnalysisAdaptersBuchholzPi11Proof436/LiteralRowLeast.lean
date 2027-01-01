import OrdinalAnalysisAdaptersBuchholzPi11Proof436.LiteralRowFiber
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open Aperture.Bridge
open L2Logic.Arithmetized L2Logic.L2 L2Logic.ACA0.Context LogicCommon.Hilbert
open L2Logic.Pi11CA0.Accessibility
open _root_.ParameterFreeReaders.Buchholz.ID.ND (relationOperator)

theorem shiftedFiber {T : L2Form→Prop} {Γ : List L2Form}
    (p : PR 2) (op : PR 3) (F : Formula) {n : Nat} (ts : Fin n→PATerm) (S : Nat)
    (h : ∀ v : PATerm,CtxEquiv T Γ (.mem v S) (litFormula p op (Fin.cases v ts) F))
    (x v : PATerm) :
    CtxEquiv T Γ (.mem v S) (litFormula p op (Fin.cases v (Fin.cases x ts)) F.shiftParams) :=
  (h v).trans (CtxEquiv.ofForm (nnfRename p op F (Fin.cases v ts)
        (Fin.cases v (Fin.cases x ts)) (renLift Nat.succ) (by
          intro k
          cases k with
          | zero=>rfl
          | succ k=>simp [renLift,termAtConsSucc])))

theorem relationRowProgressFromFailure {T : L2Form→Prop} {Γ : List L2Form} (p : PR 2) (op : PR 3)
    (i S : Nat) (R : Formula) (hR : R.lower i) (scope : ∀ k∈R.free,k<2)
    (F : Formula) {n : Nat} (ts : Fin n→PATerm)
    (hF : ∀ v : PATerm,CtxEquiv T Γ (.mem v S) (litFormula p op (Fin.cases v ts) F))
    (hNo : Deriv T Γ (.neg (litFormula p op ts (.ex (.conj
      ((relationOperator i R).replace i F.shiftParams) F.neg))))) :
    Deriv T Γ ((edgeProgressRel p op R S).compile Fin.elim0) := by
  let A : Formula := (relationOperator i R).replace i F.shiftParams
  let fail := A.conj F.neg
  have noAll : Deriv T Γ ((Relation.all (.neg (nnfRelation p op fail (n+1)))).compile ts) :=
    (FormEquiv.doubleNeg _).mp hNo
  apply Relation.allCompileIntroFresh (.imp (edgePredRel p op R S) (.mem S (.proj 0))) Fin.elim0 []
  intro y _ _ _
  let am : Fin 1→PATerm:=singletonTerm (.var y)
  have ee : (Fin.cases (.var y) Fin.elim0 : Fin 1→PATerm)=am := by
    funext k
    exact Fin.cases rfl (fun j=>Fin.elim0 j) k
  rw [ee]
  apply introImp
  let P:= (edgePredRel p op R S).compile am
  let Δ:=Γ++[P]
  let xs : Fin (n+1)→PATerm:=Fin.cases (.var y) ts
  have ext : ∀ f∈Γ,f∈Δ:=fun _ hf=>List.mem_append_left _ hf
  have pre : Deriv T Δ (litFormula p op xs (relationOperator S R)) :=
    (relationOperatorReadback p op R scope S xs).mpr (hyp (p:=P) (by simp [Δ]))
  have replace := nnfReplaceMem (T:=T) (Γ:=Δ) p op (relationOperator i R) i S F.shiftParams xs
    (fun v=>shiftedFiber p op F ts S (fun w=>(hF w).weakenTo ext) (.var y) v)
  rw [relationOperatorReplaceRef R i S hR] at replace
  have a : Deriv T Δ (litFormula p op xs A) := replace.mp pre
  have nf:=Relation.allCompileElim (.neg (nnfRelation p op fail (n+1))) ts (.var y) (weaken noAll ext)
  have c : Deriv T Δ (litFormula p op xs F) := by
    apply fromFalse
    let Ψ:=Δ++[.neg (litFormula p op xs F)]
    have ex2 : ∀ f∈Δ,f∈Ψ:=fun _ hf=>List.mem_append_left _ hf
    have hn : Deriv T Ψ (litFormula p op xs F.neg) :=
      (nnfNeg p op F (n+1) xs).mpr (hyp (p:=.neg (litFormula p op xs F)) (by simp [Ψ]))
    have bad : Deriv T Ψ (litFormula p op xs fail) :=
      (under T Ψ).and_intro (weaken a ex2) hn
    exact literalBot bad (weaken nf ex2)
  exact (projMemEquiv am S 0).mpr ((hF (.var y)).weakenTo ext |>.mpr c)

/-- Full later-language leastness for an actual predecessor row. The
predicate can mention every row; comprehension uses a fresh set name
and the least-set axiom is instantiated at that name. -/
theorem relationRowLeast {T : L2Form→Prop} (p : PR 2) (op : PR 3) (i : Nat)
    (R : Formula) (hR : R.lower i) (scope : ∀ k∈R.free,k<2)
    (F : Formula) (t : NTerm) {n : Nat} (ts : Fin n→PATerm) (Γ : List L2Form)
    (hRow : Deriv T Γ (rowSpec (runtimeRowData p op i R hR)))
    (hMem : Deriv T Γ (litFormula p op ts (.row i t true)))
    (hNo : Deriv T Γ (.neg (litFormula p op ts (.ex (.conj ((relationOperator i R).replace i F.shiftParams) F.neg))))) :
    Deriv T Γ (litFormula p op ts (F.at t)) := by
  let Rf:=nnfRelation p op F (n+1)
  let usedNum:=(List.ofFn ts).flatMap PALogic.Spec.PA.Term.vars
  let x:=PALogic.PAControls.freshVar usedNum
  have hx (j : Fin n) : x∉(ts j).vars:=by
    intro he
    have h:=List.mem_flatMap.mpr ⟨ts j,List.mem_ofFn.mpr ⟨j,rfl⟩,he⟩
    exact PALogic.PAControls.freshVar_not_mem usedNum h
  let usedSet:=(Γ.flatMap L2Logic.L2.Form.freeSetVars)++(Rf.compile (Fin.cases (.var x) ts)).freeSetVars++
    (litFormula p op ts (F.at t)).freeSetVars
  let S:=PALogic.PAControls.freshVar usedSet
  have hFresh : S∉usedSet:=PALogic.PAControls.freshVar_not_mem usedSet
  have he:=Relation.relationFiberDerives (T:=T) (Γ:=Γ) Rf ts S x (fun h=>hFresh (by simp [usedSet,h]))
  apply ex1Elim he
  · let Δ:=Γ++[Relation.relationFiberSpec Rf ts S x]
    have ext : ∀ f∈Γ,f∈Δ:=fun _ hf=>List.mem_append_left _ hf
    have fib : ∀ v : PATerm,CtxEquiv T Δ (.mem v S) (litFormula p op (Fin.cases v ts) F) :=
      fun v=>fiberAt Rf ts S x hx (hyp (by simp [Δ])) v
    have prog := relationRowProgressFromFailure p op i S R hR scope F ts fib (weaken hNo ext)
    have prog2 := (rowProgressEquiv p op i R hR S).mpr prog
    have incl := rowLeastSet p op i R hR S (weaken hRow ext) prog2
    let a:=ntermAt ts t
    have step : Deriv T Δ (.imp (.mem a i) (.mem a S)) := by
      simpa [L2Logic.L2.Form.subst0,PALogic.Spec.PA.Term.subst,a] using all0Elim incl a (by trivial)
    have node := (rowReadbackEquiv p op ts i t).mp (weaken hMem ext)
    exact (nnfAt (T:=T) p op F ts t).mp ((fib a).mp (mp step node))
  · intro B hB hS
    apply hFresh
    have h:=List.mem_flatMap.mpr ⟨B,hB,hS⟩
    simp [usedSet,h]
  · intro hS
    exact hFresh (by simp [usedSet,hS])

#print axioms relationRowLeast
end ParameterFreeReaders.Buchholz.ID.Candidates
