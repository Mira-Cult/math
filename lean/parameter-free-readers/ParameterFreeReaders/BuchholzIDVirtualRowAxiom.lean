import ParameterFreeReaders.BuchholzIDEquality
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID

/-- A finite rank-zero source axiom can be interpreted after replacing
a row atom by any unary formula: explicitly split the finitely many
numerical equalities that can make a row pair complementary. -/
structure RowPair where
  row : Nat
  posTerm : NTerm
  negTerm : NTerm
  deriving DecidableEq

def RowPair.eqFormula (eq : Nat) (r : RowPair) : Formula :=
  .arith eq [r.negTerm,r.posTerm] true

def rowPair? (a b : Formula) : Option RowPair :=
  match a,b with
  | .row i t true,.row j u false=>if i=j then some ⟨i,t,u⟩ else none
  | _,_=>none

def rowPairs (Γ : Sequent) : List RowPair :=
  Γ.flatMap (fun a=>Γ.filterMap (rowPair? a))

theorem rowPairExact {a b : Formula} {r : RowPair} (h : rowPair? a b=some r) :
    a=.row r.row r.posTerm true ∧ b=.row r.row r.negTerm false := by
  cases a <;> cases b <;> simp only [rowPair?] at h
  all_goals try contradiction
  rename_i i t bp j u bq
  cases bp <;> cases bq <;> simp only at h
  all_goals try contradiction
  split at h
  · rename_i e
    simp only [Option.some.injEq] at h
    subst r; subst j
    exact ⟨rfl,rfl⟩
  · contradiction

theorem rowPairsSound {Γ : Sequent} {r : RowPair} (h : r∈rowPairs Γ) :
    Formula.row r.row r.posTerm true∈Γ ∧ Formula.row r.row r.negTerm false∈Γ := by
  obtain ⟨a,ha,h⟩:=List.mem_flatMap.mp h
  obtain ⟨b,hb,h⟩:=List.mem_filterMap.mp h
  obtain ⟨rfl,rfl⟩:=rowPairExact h
  exact ⟨ha,hb⟩

theorem rowPairsComplete {Γ : Sequent} (i : Nat) (t u : NTerm)
    (hp : Formula.row i t true∈Γ) (hn : Formula.row i u false∈Γ) :
    (⟨i,t,u⟩ : RowPair)∈rowPairs Γ := by
  apply List.mem_flatMap.mpr
  refine ⟨_,hp,?_⟩
  exact List.mem_filterMap.mpr ⟨_,hn,by simp [rowPair?]⟩

def arithmeticPart (Γ : Sequent) : Sequent :=
  Γ.filter (fun p=>match p with | .arith ..=>true | _=>false)

theorem arithmeticPartMem {Γ : Sequent} {s : Nat} {args : List NTerm} {b : Bool}
    (h : Formula.arith s args b∈Γ) : Formula.arith s args b∈arithmeticPart Γ :=
  List.mem_filter.mpr ⟨h,rfl⟩

theorem arithmeticPartSound {Γ : Sequent} {a : Formula} (h : a∈arithmeticPart Γ) :
    a∈Γ ∧ a.arithmeticLiteral := by
  obtain ⟨h,he⟩:=List.mem_filter.mp h
  exact ⟨h,by cases a <;> simp_all [Formula.arithmeticLiteral]⟩

theorem groundEvalArgs (xs : List NTerm) (env : Nat→Nat) :
    (xs.map (NTerm.subst (groundSub env))).map (NTerm.eval env)=xs.map (NTerm.eval env) := by
  simp only [List.map_map,Function.comp_def,NTerm.groundSubEval]
  rfl

theorem groundPairCase {truth : Nat→List Nat→Bool} {Γ : Sequent} {a b : Formula}
    (ha : a∈Γ) (hb : b∈Γ) (ra : a.rank=0) (env : Nat→Nat)
    (he : (a.subst (groundSub env)).neg=b.subst (groundSub env)) :
    (∃ s args sign,Formula.arith s args sign∈Γ ∧ truth s (args.map (NTerm.eval env))=sign) ∨
      (∃ r∈rowPairs Γ,r.posTerm.eval env=r.negTerm.eval env) := by
  cases a with
  | arith s xs sign =>
    cases b with
    | arith s' ys sign' =>
      simp only [Formula.subst,Formula.neg,Formula.arith.injEq] at he
      obtain ⟨e,ex,es⟩:=he
      subst s'
      have hv := congrArg (List.map (NTerm.eval env)) ex
      rw [groundEvalArgs,groundEvalArgs] at hv
      apply Or.inl
      by_cases h : truth s (xs.map (NTerm.eval env))=sign
      · exact ⟨s,xs,sign,ha,h⟩
      · refine ⟨s,ys,sign',hb,?_⟩
        rw [←hv,←es]
        cases ht : truth s (xs.map (NTerm.eval env)) <;> cases sign <;> simp_all
    | row => contradiction
    | conj => contradiction
    | disj => contradiction
    | all => contradiction
    | ex => contradiction
  | row i t sign =>
    cases b with
    | row j u sign' =>
      simp only [Formula.subst,Formula.neg,Formula.row.injEq,NTerm.groundSubEval,NTerm.num.injEq] at he
      obtain ⟨ei,et,eb⟩:=he
      subst j
      cases sign
      · have hs : sign'=true := by simpa using eb.symm
        subst sign'
        exact Or.inr ⟨⟨i,u,t⟩,rowPairsComplete i u t hb ha,et.symm⟩
      · have hs : sign'=false := by simpa using eb.symm
        subst sign'
        exact Or.inr ⟨⟨i,t,u⟩,rowPairsComplete i t u ha hb,et⟩
    | arith => contradiction
    | conj => contradiction
    | disj => contradiction
    | all => contradiction
    | ex => contradiction
  | conj => simp [Formula.rank] at ra
  | disj => simp [Formula.rank] at ra
  | all => simp [Formula.rank] at ra
  | ex => simp [Formula.rank] at ra

def equalizedClause {B : Bank} {truth : Nat→List Nat→Bool} {Γ : Sequent} (eq : Nat) (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y)
    (h : OpenAxValid truth Γ) :
    StandardProof B truth (arithmeticPart Γ ++ (rowPairs Γ).map (RowPair.eqFormula eq)) :=
  .arithmeticClause _ (by
    intro a ha
    rcases List.mem_append.mp ha with ha|ha
    · exact (arithmeticPartSound ha).2
    · obtain ⟨r,hr,rfl⟩:=List.mem_map.mp ha
      trivial)
    (by
      intro env
      rcases h env with hp|ha
      · obtain ⟨a,ha,hn,hr⟩:=hp
        obtain ⟨b,hb,rfl⟩:=List.mem_map.mp ha
        obtain ⟨c,hc,he⟩:=List.mem_map.mp hn
        have hr' : b.rank=0 := by simpa [Formula.rank_subst] using hr
        rcases groundPairCase (truth:=truth) hb hc hr' env he.symm with ha|hr
        · obtain ⟨s,args,sign,hs,ht⟩:=ha
          exact ⟨s,args,sign,List.mem_append.mpr (Or.inl (arithmeticPartMem hs)),ht⟩
        · obtain ⟨r,hr,he⟩:=hr
          exact ⟨eq,[r.negTerm,r.posTerm],true,List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨r,hr,rfl⟩)),
            (hEq _ _).mpr he.symm⟩
      · obtain ⟨s,args,sign,hs,ht⟩:=ha
        exact ⟨s,args,sign,List.mem_append.mpr (Or.inl (arithmeticPartMem hs)),ht⟩)

theorem replaceRowPairEq (F : Formula) (j : Nat) (r : RowPair) :
    ((Formula.row r.row r.negTerm false).replace j F,
      (Formula.row r.row r.posTerm true).replace j F)=
      (if r.row=j then ((F.at r.negTerm).neg,F.at r.posTerm)
      else (.row r.row r.negTerm false,.row r.row r.posTerm true)) := by
  by_cases h : r.row=j <;> simp [Formula.replace,h]

def replacePairProof {B truth} (eq : Nat) (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y)
    (F : Formula) (j : Nat) (r : RowPair) :
    StandardProof B truth [(Formula.row r.row r.negTerm false).replace j F,
      (Formula.row r.row r.posTerm true).replace j F,(r.eqFormula eq).neg] := by
  by_cases h : r.row=j
  · simp only [Formula.replace,h,↓reduceIte,RowPair.eqFormula,Formula.neg]
    exact StandardProof.equalityTransport eq hEq F r.negTerm r.posTerm
  · simp only [Formula.replace,h,↓reduceIte,RowPair.eqFormula,Formula.neg]
    exact StandardProof.equalityTransport eq hEq (.row r.row (.var 0) true) r.negTerm r.posTerm

def dischargeRowPairs {B : Bank} {truth : Nat→List Nat→Bool} {Γ : Sequent} (eq : Nat) (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y)
    (F : Formula) (j : Nat) (rs : List RowPair)
    (hr : ∀ r∈rs,Formula.row r.row r.posTerm true∈Γ ∧ Formula.row r.row r.negTerm false∈Γ)
    (d : StandardProof B truth (rs.map (RowPair.eqFormula eq) ++ Γ.map (fun a=>a.replace j F))) :
    StandardProof B truth (Γ.map (fun a=>a.replace j F)) :=
  match rs with
  | [] => d
  | r::rs =>
    dischargeRowPairs eq hEq F j rs (fun a ha=>hr a (List.mem_cons_of_mem _ ha))
      (.cut _ (r.eqFormula eq) d
        ((replacePairProof eq hEq F j r).weaken (by
          intro a ha
          rcases List.mem_cons.mp ha with ha|ha
          · exact List.mem_cons.mpr (Or.inr (List.mem_append.mpr (Or.inr
              (List.mem_map.mpr ⟨_,(hr r List.mem_cons_self).2,ha.symm⟩))))
          · rcases List.mem_cons.mp ha with ha|ha
            · exact List.mem_cons.mpr (Or.inr (List.mem_append.mpr (Or.inr
                (List.mem_map.mpr ⟨_,(hr r List.mem_cons_self).1,ha.symm⟩))))
            · exact List.mem_cons.mpr (Or.inl (List.mem_singleton.mp ha)))))

/-- Concrete open-axiom source replacement, including numerical
coincidences of row literals. The resulting proof may contain
quantified formulas; it is not an illicit generalized initial axiom. -/
def replaceOpenAxiom {B : Bank} {truth : Nat→List Nat→Bool} {Γ : Sequent} (eq : Nat) (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y)
    (F : Formula) (j : Nat) (h : OpenAxValid truth Γ) :
    StandardProof B truth (Γ.map (fun a=>a.replace j F)) :=
  dischargeRowPairs eq hEq F j (rowPairs Γ) (fun _ hr=>rowPairsSound hr)
    ((equalizedClause eq hEq h).weaken (by
      intro a ha
      rcases List.mem_append.mp ha with ha|ha
      · have hm := arithmeticPartSound ha
        exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨a,hm.1,by cases a <;> simp_all [Formula.arithmeticLiteral,Formula.replace]⟩))
      · exact List.mem_append.mpr (Or.inl ha)))

#print axioms equalizedClause
#print axioms replaceOpenAxiom
#print axioms rowPairsSound
#print axioms groundPairCase

end ParameterFreeReaders.Buchholz.ID
