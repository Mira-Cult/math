import ParameterFreeReadersCoding.GuardedGraphSource
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open ParameterFreeReaders.Buchholz.ID.ND (mergeDisj)
variable {B : Bank} {truth : Nat→List Nat→Bool}

/-- Transport configuration accessibility between two exact graph
presentations of the same configuration, under literal arithmetic
side guards. No transition or accessibility premise is hidden. -/
def graphTransportGuarded (i src dst : Nat) (as bs : List NTerm) (gs : List Guard)
    (h : ∀ env c, (∀ g∈gs,g.holds truth env) → truth src (as.map (NTerm.eval env)++[c])=true →
      truth dst (bs.map (NTerm.eval env)++[c])=true) :
    StandardProof B truth ((graphOK i dst bs).neg::graphOK i src as::gs.map Guard.falseLit) := by
  refine .weaken ?_ (StandardProof.all ((graphOK i dst bs).neg::gs.map Guard.falseLit)
    (.disj (.arith src ((as.map (NTerm.rename Nat.succ))++[.var 0]) false) (.row i (.var 0) true)) ?_)
  · simp only [Sequent.Sub,List.mem_cons,graphOK]; grind
  · apply mergeDisj
    simp only [List.map_cons,Formula.neg_rename,graphOK_shift]
    let P := Formula.row i (.var 0) true
    let R := Formula.arith src ((as.map (NTerm.rename Nat.succ))++[.var 0]) false
    let gs' := (gs.map (fun g=>g.shift 1)).map Guard.falseLit
    have he : (gs.map Guard.falseLit).map (Formula.rename Nat.succ)=gs' := by
      simp only [gs',List.map_map]
      congr 1
    rw [he]
    let Γ : Sequent := P::R::gs'
    change StandardProof B truth (P::R::(graphOK i dst (bs.map (NTerm.rename Nat.succ))).neg::gs')
    have d : StandardProof B truth ((graphOK i dst (bs.map (NTerm.rename Nat.succ))).neg::Γ) := by
      rw [graphBad]
      apply StandardProof.ex _ _ (.var 0)
      rw [graphBadBodyAt]
      apply StandardProof.conj
      · let D := Formula.arith dst ((bs.map (NTerm.rename Nat.succ))++[.var 0]) true
        have a : StandardProof B truth (D::R::gs') := by
          apply StandardProof.arithmeticClause
          · intro q hq
            simp only [List.mem_cons] at hq
            rcases hq with rfl|rfl|hq
            · trivial
            · trivial
            · obtain ⟨g,hg,rfl⟩:=List.mem_map.mp hq; trivial
          · intro env
            have hmap (xs : List NTerm) : (xs.map (NTerm.rename Nat.succ)).map (NTerm.eval env)=xs.map (NTerm.eval (env ∘ Nat.succ)) := by
              simp only [List.map_map]
              congr 1
              funext t; exact NTerm.evalRename t Nat.succ env
            by_cases hg : ∀ g∈gs,g.holds truth (env ∘ Nat.succ)
            · by_cases hc : truth src (as.map (NTerm.eval (env ∘ Nat.succ))++[env 0])=true
              · refine ⟨dst,(bs.map (NTerm.rename Nat.succ))++[.var 0],true,List.mem_cons_self,?_⟩
                rw [List.map_append,hmap]
                exact h _ _ hg hc
              · refine ⟨src,(as.map (NTerm.rename Nat.succ))++[.var 0],false,List.mem_cons_of_mem _ List.mem_cons_self,?_⟩
                rw [List.map_append,hmap]
                change truth src (as.map (NTerm.eval (env ∘ Nat.succ))++[env 0])=false
                cases he:truth src (as.map (NTerm.eval (env ∘ Nat.succ))++[env 0]) <;> simp_all
            · classical
              have hfail : ∃ g∈gs,¬g.holds truth (env ∘ Nat.succ) := by
                by_cases hno : ∃ g∈gs,¬g.holds truth (env ∘ Nat.succ)
                · exact hno
                · exact False.elim (hg (fun g hm=>Classical.byContradiction (fun hn=>hno ⟨g,hm,hn⟩)))
              obtain ⟨g,hm,hbad⟩:=hfail
              let g' := g.shift 1
              have hm' : g'.falseLit∈gs' := List.mem_map.mpr ⟨g',List.mem_map.mpr ⟨g,hm,rfl⟩,rfl⟩
              have hn' : ¬g'.holds truth env := fun hyes=>hbad ((Guard.shiftHold _ _ _ _).mp hyes)
              refine ⟨g'.symbol,g'.args,!g'.sign,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm'),?_⟩
              unfold Guard.holds at hn'
              cases hb:g'.sign <;> cases er:truth g'.symbol (g'.args.map (NTerm.eval env)) <;> simp [hb,er] at hn' ⊢
        exact .weaken (by simp only [Sequent.Sub,List.mem_cons,D,Γ]; grind) a
      · exact .weaken (by simp only [Sequent.Sub,List.mem_cons,List.not_mem_nil,or_false,P,Γ,Formula.neg]; grind) (.identity P.neg)
    exact .weaken (by simp only [Sequent.Sub,List.mem_cons,Γ]; grind) d

#print axioms graphTransportGuarded
end ParameterFreeReaders.Buchholz.ID.Candidates
