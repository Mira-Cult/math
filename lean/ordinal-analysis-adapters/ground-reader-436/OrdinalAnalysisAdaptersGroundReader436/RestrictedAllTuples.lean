import OrdinalAnalysisAdaptersGroundReader436.RestrictedNewRow
import OrdinalAnalysisAdaptersGroundReader436.RestrictedProjectOpen
import OrdinalAnalysisAdaptersGroundReader436.TupleProofs
/-! Uniform literal RCA/WKL proof family for every finite recursive
Cantor tuple. The source calculus is the unchanged published checker. -/
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
namespace Ground.Tuple.Edge
open L2Logic.L2 L2Logic.RCA0 L2Logic.RCA0.Context LogicCommon.Hilbert
open L2Logic.RCA0.Least (project lexMinimum renameBound)
open L2Logic.RCA0.Least.TupleRows
open L2Logic.CodedOmega
open L2Logic.ACA0.PRWellFoundedness
open L2Logic.ACA0.Context (graph graphFreeFresh compileScope safeNumZero safeNumSuccSelf boundNums boundNums_subst)
open PALogic.Spec.PA (Term)
open TraceArithmetic (assumeF obtainEx safe)
private theorem coordHigh (n j x : Nat) (h : x∈coords n j) : 20≤x := by
  obtain ⟨i,_,e⟩:=coordsMem.mp h; simp [coord] at e; omega
private theorem auxHigh (n j x : Nat) (h : x∈auxs n j) : 20≤x := by
  obtain ⟨i,_,e⟩:=auxsMem.mp h; simp [aux] at e; omega
private theorem blocks (n j k : Nat) (h : j+n<k) :
    ∀ x∈coords n j++auxs n j,x∉coords n k++auxs n k := by
  intro x a b
  rcases List.mem_append.mp a with a|a <;> rcases List.mem_append.mp b with b|b
  · exact coordDisjoint n j k h x (by rw [coordOld]; exact a) (by rw [coordNew]; exact b)
  · exact coordAuxDistinct _ _ _ _ _ a b
  · exact coordAuxDistinct _ _ _ _ _ b a
  · exact auxDisjoint n j k h x (by rw [auxOld]; exact a) (by rw [auxNew]; exact b)
private theorem coordsAuxUnique (n j : Nat) : (coords n j++auxs n j).Nodup := by
  exact List.nodup_append.mpr ⟨coordNodup _ _,auxNodup _ _,fun x hx b hb eq=>coordAuxDistinct _ _ _ _ _ hx (eq.symm ▸ hb)⟩
private theorem descClosed (n x : Nat) :
    x∉(descendingGraph (rel (predicate n) (v 2) (v 1))).freeNumVars := by
  by_cases h0 : x=0
  · subst x; simp [descendingGraph,Form.freeNumVars]
  · by_cases h1 : x=1
    · subst x; simp [descendingGraph,Form.freeNumVars]
    · by_cases h2 : x=2
      · subst x; simp [descendingGraph,Form.freeNumVars]
      · have f : x∉(rel (predicate n) (v 2) (v 1)).freeNumVars := by
          apply graphFreeFresh (compileScope (predicate n))
          · intro i
            have e : i=0∨i=1 := by omega
            rcases e with h|h
            · rw [h]; change x∉(v 2).vars; simp [v,Term.vars,h2]
            · rw [h]; change x∉(v 1).vars; simp [v,Term.vars,h1]
          · simp [Term.num,Term.vars]
        simp [descendingGraph,g,gNext,graphMember,Form.ex0,Form.freeNumVars,Form.and,pairFormula,v,Term.vars,h0,h1,h2,f]

private theorem oldDataFresh (n j x : Nat) (h0 : x≠0) (h1 : x≠1) (h3 : x≠3)
    (hc : x∉coords n j) (ha : x∉auxs n j) :
    x∉(mixRecord n j j (v 0) (v 1) (v 3)).freeNumVars := by
  have m := bodyFresh n j (v 1) x (by simpa [v,Term.vars] using h1) hc ha
  simp [mixRecord,recordAt,mixedSame,Form.and,Form.freeNumVars,pairFormula,v,Term.vars,h0,h1,h3,m]
private theorem oldEnvelope {Γ : List Form} (n j : Nat) (d : D Γ (row n j)) :
    D Γ (project ([1,0,3]++auxs n j) (mixRecord n j j (v 0) (v 1) (v 3))) := by
  let p := Form.ex0 0 (.ex0 3 (project (auxs n j) (mixRecord n j j (v 0) (v 8) (v 3))))
  have dp : D Γ (.ex0 8 p) := by simpa [p,row,matrix,mixRecord,mixedSame,recordAt,record] using d
  have fresh1 : 1∉p.freeNumVars := by
    have bf := bodyFresh n j (v 8) 1 (by decide)
      (fun m=>by have q:=coordHigh _ _ _ m; omega) (lowAux _ _ _ (by decide))
    simp [p,Form.ex0,Form.freeNumVars,projectFree,mixRecord,mixedSame,recordAt,pairFormula,Form.and,v,Term.vars,bf]
  have bn (x : Nat) (hx : x=1∨x=8) : x∉boundNums p := by
    simp [p,Form.ex0,boundNums,projectBoundNames,mixRecordNoBind,
      show x≠0 by omega,show x≠3 by omega,lowAux n j x (by omega)]
  have dr := renameBound (x:=8) (y:=1) (by decide) fresh1 (bn 8 (by decide)) (bn 1 (by decide)) dp
  unfold p at dr
  simp only [Form.ex0,Form.subst0,show 0≠8 by decide,show 3≠8 by decide,ite_false] at dr
  rw [projectSubst _ _ _ _ (lowAux _ _ _ (by decide)),mixRecordSubst _ _ _ _ _ _ _ _ (by decide)] at dr
  simpa [projectAppend,project,Term.subst,v,Form.ex0] using dr

private theorem nextEnvelope {Γ : List Form} (d : D Γ totalGraph) :
    D Γ (project [2,4] (recordAt (.succ (v 0)) (v 2) (v 4))) := by
  have e : D Γ (.ex0 1 (graphMember 0 3 (.succ (v 0)) (v 1))) :=
    all0Elim (x:=0) (p:=Form.ex0 1 (g 0 1)) d (.succ (v 0)) (safe rfl)
  have q : D Γ (.ex0 2 (graphMember 0 3 (.succ (v 0)) (v 2))) :=
    renameBound (x:=1) (y:=2) (by decide) (by decide) (by decide) (by decide) e
  have replace : D [] (.imp (graphMember 0 3 (.succ (v 0)) (v 2))
      (.ex0 4 (recordAt (.succ (v 0)) (v 2) (v 4)))) := by
    apply assumeF
    intro h
    exact renameBound (x:=3) (y:=4) (by decide) (by decide) (by decide) (by decide) h
  exact mp (lift (projectMap [2] replace)) q

private theorem earlierEdge {Γ : List Form} (n j k : Nat)
    (hj : floor n≤j) (hk : floor n≤k)
    (down : D Γ (descendingGraph (rel (predicate n) (v 2) (v 1))))
    (current : D Γ (recordAt (v 0) (v 1) (v 3)))
    (next : D Γ (recordAt (.succ (v 0)) (v 2) (v 4)))
    (old : D Γ (body n j (v 1))) (new : D Γ (body n k (v 2))) :
    D Γ (earlierR (coordRoster n j k)) := by
  have edge := mp (mp (all0Self (all0Self (all0Self down))) (ex0Self 3 current))
    (show D Γ gNext from ex0Intro (s:=v 4) (safe rfl) next)
  rw [earlierMatch]
  exact mp (mp (mp (lift (compareRows n j k hj hk)) edge) old) new

/-- Literal contradiction in the restricted source, for each external
finite dimension. This uses the checked least-number and decoding
derivations, not a model truth to provability shortcut. -/
theorem allTupleContradiction (n : Nat) :
    D [totalGraph,descendingGraph (rel (predicate n) (v 2) (v 1))] Form.bot := by
  let j := floor n
  let k := j+n+1
  have h : j+n<k := by omega
  let Γ := [totalGraph,descendingGraph (rel (predicate n) (v 2) (v 1))]
  have initFresh (x : Nat) : x∉Γ.flatMap Form.freeNumVars := by
    simp [Γ,totalGraph,g,graphMember,Form.ex0,Form.and,Form.freeNumVars,pairFormula,v,Term.vars,descClosed]
  let keep := [1,0,3,2,4]++auxs n j++coords n k++auxs n k
  have hold (x : Nat) (m : x∈keep) : x∉coords n j := by
    intro z
    have high := coordHigh _ _ _ z
    simp only [keep,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with (((((e|e|e|e|e)|e)|e)|e)) <;> try omega
    · exact coordAuxDistinct _ _ _ _ _ z e
    · exact blocks n j k h x (List.mem_append_left _ z) (List.mem_append_left _ e)
    · exact blocks n j k h x (List.mem_append_left _ z) (List.mem_append_right _ e)
  have low := mp (lift (rowMinimum n j)) (hyp (Γ:=Γ) List.mem_cons_self)
  apply openLexFresh (coords n j) keep (row n j)
    (fun x m=>by have t:=coordHigh _ _ _ m; omega) (coordNodup _ _)
    (fun x _=>initFresh x) (fun x m=>⟨hold x m,rowFree _ _ _ (hold x m),initFresh x⟩) low
  intro Δ inc rowD mins fresh
  let oldKeep := [2,4]++coords n k++auxs n k
  let oldNames := [1,0,3]++auxs n j
  have ofresh (x : Nat) (m : x∈oldNames) : x∉Δ.flatMap Form.freeNumVars := by
    apply fresh x
    simp only [oldNames,keep,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at m ⊢
    tauto
  have okeep (x : Nat) (m : x∈oldKeep) : x∉oldNames ∧
      x∉(mixRecord n j j (v 0) (v 1) (v 3)).freeNumVars ∧ x∉Δ.flatMap Form.freeNumVars := by
    have src : x∈keep := by
      simp only [oldKeep,keep,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at m ⊢
      tauto
    have noA : x∉auxs n j := by
      intro u; simp only [oldKeep,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with (m|m)|m
      · rcases m with e|e <;> have big:=auxHigh _ _ _ u <;> omega
      · exact blocks n j k h x (List.mem_append_right _ u) (List.mem_append_left _ m)
      · exact blocks n j k h x (List.mem_append_right _ u) (List.mem_append_right _ m)
    have neq (a : Nat) (ha : a=0∨a=1∨a=3) : x≠a := by
      intro e
      simp only [oldKeep,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with (m|m)|m
      · rcases m with f|f <;> omega
      · have big:=coordHigh _ _ _ m; omega
      · have big:=auxHigh _ _ _ m; omega
    exact ⟨by simp [oldNames,noA,neq 0 (by decide),neq 1 (by decide),neq 3 (by decide)],
      oldDataFresh _ _ _ (neq 0 (by decide)) (neq 1 (by decide)) (neq 3 (by decide))
        (hold _ src) noA,fresh _ src⟩
  apply openProject oldNames oldKeep _ (by
    simp [oldNames,auxNodup,lowAux n j 0 (by decide),lowAux n j 1 (by decide),lowAux n j 3 (by decide)])
    ofresh okeep (oldEnvelope n j rowD)
  intro Θ incO oldData freshO
  have oldTuple : D Θ (body n j (v 1)) := by simpa [mixedSame] using right oldData
  have current : D Θ (recordAt (v 0) (v 1) (v 3)) := left oldData
  have total : D Θ totalGraph := hyp (incO _ (inc _ List.mem_cons_self))
  let newNames := coords n k++auxs n k
  have newKeep : ∀ x∈newNames,x∉[2,4] ∧ x∉(recordAt (.succ (v 0)) (v 2) (v 4)).freeNumVars ∧ x∉Θ.flatMap Form.freeNumVars := by
    intro x m
    have big : 20≤x := by
      rcases List.mem_append.mp m with m|m
      · exact coordHigh _ _ _ m
      · exact auxHigh _ _ _ m
    exact ⟨by simp [show x≠2 by omega,show x≠4 by omega],
      by simp [recordAt,pairFormula,Form.and,Form.freeNumVars,v,Term.vars,
        show x≠0 by omega,show x≠2 by omega,show x≠4 by omega],
      freshO x (by simp [oldKeep,newNames] at m ⊢; tauto)⟩
  apply openProject [2,4] newNames _ (by decide)
    (fun x m=>freshO x (List.mem_append_left _ (List.mem_append_left _ m))) newKeep (nextEnvelope total)
  intro Ξ incN nextData freshN
  have nt := L2Logic.RCA0.Least.TupleRows.total n k (v 2) (by
    intro x m
    have big : 20≤x := by
      rcases List.mem_append.mp m with m|m
      · exact coordHigh _ _ _ m
      · exact auxHigh _ _ _ m
    simp [v,Term.vars,show x≠2 by omega])
  have candidates : D Ξ (project newNames (body n k (v 2))) := by
    rw [projectAppend]; exact lift nt
  apply openProject newNames [] _ (coordsAuxUnique _ _) freshN (by simp) candidates
  intro Ω incT nextTuple _
  have down : D Ω (descendingGraph (rel (predicate n) (v 2) (v 1))) :=
    hyp (incT _ (incN _ (incO _ (inc _ (by simp [Γ])))))
  have earlierD := earlierEdge n j k (by rfl) (by omega) down
    (weaken current (fun f m=>incT _ (incN _ m))) (weaken nextData incT)
    (weaken oldTuple (fun f m=>incT _ (incN _ m))) nextTuple
  have rwD := newRow n j k h (weaken nextData incT) nextTuple
  apply rejectEarlier _ _ (rosterRowGood n j k h)
    (by rw [coordOld]; intro x m; have a:=coordHigh _ _ _ m; omega)
    (by rw [coordNew]; intro x m; have a:=coordHigh _ _ _ m; omega)
    (rowFree _ _ _ (fun m=>by have a:=coordHigh _ _ _ m; omega))
    (rowFree _ _ _ (fun m=>by have a:=coordHigh _ _ _ m; omega))
    (by rw [rowBounds]; simp [lowAux n j 1 (by decide)])
    (by rw [rowBounds]; simp [lowAux n j 2 (by decide)]) _ rwD earlierD
  rw [coordOld]
  intro f m
  exact weaken (mins f m) (fun a h=>incT _ (incN _ (incO _ h)))

theorem allTupleDerives (n : Nat) :
    Derives false (wellOrderFormula (.eq .zero .zero) (rel (predicate n) (v 2) (v 1))) :=
  Ground.TupleProofs.byProjectedComparison (allTupleContradiction n) (hilbert.imp_id _)

theorem allTupleChecks (n : Nat) :
    ∃ c, Ground.Source.check false (predicate n,c)=true ∧ Ground.Source.check true (predicate n,c)=true := by
  obtain ⟨c,ok⟩:=L2Logic.RCA0.Least.sharedCertificate (allTupleDerives n)
  exact ⟨c,ok false,ok true⟩
#print axioms allTupleDerives
#print axioms allTupleChecks
end Ground.Tuple.Edge
