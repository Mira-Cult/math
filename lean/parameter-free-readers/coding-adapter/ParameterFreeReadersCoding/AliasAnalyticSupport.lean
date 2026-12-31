import ParameterFreeReadersCoding.AliasRowSupport
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open ParameterFreeReaders
open _root_.ParameterFreeReaders.Buchholz.ID.ND
open PRSource (graphAtom graphBody)

theorem aliasTemplateSupport (s : RuntimeSymbols) (N : Nat) (A : NamedTy)
    (ha : A.general) (P : Nat→Prop) (hs : P s.stepRow) (hOracle : P (3+N))
    (hRefs : ∀ k∈A.references,k<N → P (3+k)) :
    rowSupport P (aliasTemplate s N A) := by
  classical
  let names : Nat→Formula := fun k=>if k∈A.references then analyticNames N k else truePred
  unfold aliasTemplate
  rw [badWitnessNamesRef s A ha (analyticNames N) names _ _ _ (fun k hk=>by simp [names,hk])]
  apply rowSupportBadWitness _ _ hs _ _ _ ha
  · intro k
    by_cases hk:k∈A.references
    · simp only [names,ite_eq_left hk,analyticNames]
      split
      next hn=>exact ⟨by trivial,hRefs k hk hn⟩
      next=>trivial
    · simp [names,hk,truePred,rowSupport]
  · intro k; trivial
  · exact hOracle

theorem rowSupportWeaken (P Q : Nat→Prop) (F : Formula) (h : rowSupport P F)
    (hPQ : ∀ i,P i→Q i) : rowSupport Q F := by
  induction F with
  | arith=>trivial
  | row=>exact hPQ _ h
  | conj A C ia ic | disj A C ia ic=>exact ⟨ia h.1,ic h.2⟩
  | all A ia | ex A ia=>exact ia h

theorem oracleTasksSupport (P : Nat→Prop) (base : Nat) (F : Formula) (h : rowSupport P F)
    (tag : Nat) (C : Formula) (hc : (tag,C)∈oracleTasks base F) : rowSupport P C := by
  induction F generalizing base tag C with
  | arith | row=>
    have e:=congrArg Prod.snd (List.mem_singleton.mp hc)
    simp at e; rw [e]; exact h
  | conj A D ihA ihD | disj A D ihA ihD=>
    simp only [oracleTasks,List.cons_append,List.mem_cons,List.mem_append] at hc
    rcases hc with hc|hc|hc
    · exact congrArg (rowSupport P) (congrArg Prod.snd hc) ▸ h
    · exact ihA _ h.1 _ _ hc
    · exact ihD _ h.2 _ _ hc
  | all A ih | ex A ih=>
    simp only [oracleTasks,List.mem_cons] at hc
    rcases hc with hc|hc
    · exact congrArg (rowSupport P) (congrArg Prod.snd hc) ▸ h
    · exact ih _ h _ _ hc

private theorem envBindSupport (l : EnvLiteral) (b : Bool) (ts : List NTerm) (e : NTerm)
    (acc : List NTerm) (P : Nat→Prop) :
    rowSupport P (envBind l b ts e acc) ↔ rowSupport P (l.form b acc) := by
  induction ts generalizing e acc with
  | nil=>rfl
  | cons t ts ih=>cases b <;> cases l <;>
    simp [envBind,rowSupport,Formula.neg,graphBody,graphAtom,EnvLiteral.form,ih]

theorem envEvalSupport (F : Formula) (e : NTerm) (P : Nat→Prop) :
    rowSupport P (envEval F e) ↔ rowSupport P F := by
  induction F generalizing e with
  | arith | row=>rw [envEval,envBindSupport]; rfl
  | conj A C ihA ihC | disj A C ihA ihC=>simp [envEval,rowSupport,ihA,ihC]
  | all A ih | ex A ih=>simp [envEval,rowSupport,Formula.neg,graphAtom,ih]

theorem oracleNodeSupport (P : Nat→Prop) (lt eq oracle tag : Nat) (C : Formula)
    (h : rowSupport (fun j=>j=oracle ∨ P j) C) (c : OracleClause)
    (hc : c∈oracleNodeClauses lt eq oracle tag C) : rowSupport P c.result := by
  cases C with
  | arith s ts b=>
    have e:=List.mem_singleton.mp hc
    subst c
    exact ⟨by trivial,by constructor; trivial; exact (envEvalSupport _ _ _).mpr trivial⟩
  | row k t b=>
    by_cases he:k=oracle
    · subst k
      simp only [oracleNodeClauses,ite_true,List.mem_singleton] at hc
      subst c
      cases b <;> exact ⟨by trivial,by trivial,by trivial,by trivial,by trivial⟩
    · simp only [oracleNodeClauses,ite_eq_right he,List.mem_singleton] at hc
      subst c
      exact ⟨by trivial,by constructor; trivial; exact (envEvalSupport _ _ _).mpr (h.resolve_left he)⟩
  | conj A D=>
    simp only [oracleNodeClauses,List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl|rfl <;> exact ⟨by trivial,by trivial,by trivial,by trivial⟩
  | disj A D=>
    have e:=List.mem_singleton.mp hc; subst c
    exact ⟨by trivial,by trivial,by trivial,by trivial,⟨⟨by trivial,by trivial⟩,⟨by trivial,by trivial⟩⟩⟩
  | all A | ex A=>
    have e:=List.mem_singleton.mp hc; subst c
    exact ⟨by trivial,by trivial,by trivial,by trivial,by trivial⟩

theorem impChainSupport (ps : Sequent) (F : Formula) (P : Nat→Prop)
    (h : ∀ p∈ps,rowSupport P p) (hF : rowSupport P F) : rowSupport P (impChain ps F) := by
  induction ps with
  | nil=>exact hF
  | cons p ps ih=>exact ⟨(rowSupportNeg _ _).mpr (h _ List.mem_cons_self),
      ih (fun q hq=>h _ (List.mem_cons_of_mem _ hq))⟩

theorem closeNSupport (m : Nat) (F : Formula) (P : Nat→Prop) :
    rowSupport P (closeN m F) ↔ rowSupport P F := by
  induction m with
  | zero=>rfl
  | succ m ih=>exact ih

theorem checkClauseSupport (lt : Nat) (c : OracleClause) (u n : NTerm) (P : Nat→Prop)
    (h : rowSupport P c.result) : rowSupport P (c.check lt u n) := by
  unfold OracleClause.check OracleClause.matrix
  rw [closeNSupport]
  apply impChainSupport _ _ _ _ h
  intro p hp
  rcases List.mem_append.mp hp with hp|hp
  · obtain ⟨⟨k,z⟩,_,rfl⟩:=List.mem_map.mp hp; trivial
  · obtain ⟨⟨k,z⟩,_,rfl⟩:=List.mem_map.mp hp; trivial

theorem allChecksSupport (lt eq : Nat) (cs : List OracleClause) (u n : NTerm) (P : Nat→Prop)
    (h : ∀ c∈cs,rowSupport P c.result) : rowSupport P (allChecks lt eq cs u n) := by
  induction cs with
  | nil=>trivial
  | cons c cs ih=>exact ⟨checkClauseSupport _ _ _ _ _ (h c List.mem_cons_self),
      ih (fun c hc=>h c (List.mem_cons_of_mem _ hc))⟩

theorem oracleGoodSupport (lt eq : Nat) (cs : List OracleClause) (P : Nat→Prop)
    (h : ∀ c∈cs,rowSupport P c.result) : rowSupport P (oracleGood lt eq cs) :=
  ⟨by trivial,allChecksSupport _ _ _ _ _ _ h⟩

theorem analyticGoodSupport (P : Nat→Prop) (lt eq oracle : Nat) (F : Formula)
    (h : rowSupport (fun j=>j=oracle ∨ P j) F) :
    rowSupport P (analyticGood lt eq oracle F) := by
  apply oracleGoodSupport
  intro c hc
  rcases List.mem_cons.mp hc with hc|hc
  · subst c; exact ⟨by trivial,by trivial,by trivial⟩
  · obtain ⟨⟨tag,C⟩,ht,hc⟩:=List.mem_flatMap.mp hc
    exact oracleNodeSupport P lt eq oracle tag C (oracleTasksSupport _ 1 F h tag C ht) c hc

theorem analyticEdgeSupport (N : Nat) (A : NamedTy) (ha : A.general) (P : Nat→Prop)
    (hs : P 2) (href : ∀ k∈A.references,k<N → P (3+k)) :
    rowSupport P (oracleTableRel (analyticGood ltSymbol eqSymbol (3+N)
      (aliasTemplate (codedRuntimeSymbols 2) N A))) := by
  refine ⟨by trivial,(rowSupportSubst _ _ _).mpr ?_⟩
  apply analyticGoodSupport
  exact aliasTemplateSupport _ _ _ ha _ (Or.inr hs) (Or.inl rfl) (fun k hk hn=>Or.inr (href k hk hn))

#print axioms analyticEdgeSupport
end ParameterFreeReaders.Buchholz.ID.Candidates
