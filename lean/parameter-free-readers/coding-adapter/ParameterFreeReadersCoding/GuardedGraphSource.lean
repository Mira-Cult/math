import ParameterFreeReaders.BuchholzIDCandidateRules
import ParameterFreeReadersCoding.CandidateSourceStep
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open ParameterFreeReaders.Buchholz.ID.ND (mergeDisj)
variable {B : Bank} {truth : Nat→List Nat→Bool}

structure Guard where
  symbol : Nat
  args : List NTerm
  sign : Bool

def Guard.literal (g : Guard) : Formula := .arith g.symbol g.args g.sign
def Guard.falseLit (g : Guard) : Formula := g.literal.neg
def Guard.holds (g : Guard) (truth : Nat→List Nat→Bool) (env : Nat→Nat) : Prop :=
  truth g.symbol (g.args.map (NTerm.eval env))=g.sign

def Guard.shift (g : Guard) (n : Nat) : Guard := ⟨g.symbol,g.args.map (NTerm.rename (fun i=>i+n)),g.sign⟩

theorem Guard.shiftHold (g : Guard) (truth : Nat→List Nat→Bool) (env : Nat→Nat) (n : Nat) :
    (g.shift n).holds truth env↔g.holds truth (fun i=>env (i+n)) := by
  unfold Guard.shift Guard.holds
  have h : (g.args.map (NTerm.rename (fun i=>i+n))).map (NTerm.eval env)=
      g.args.map (NTerm.eval (fun i=>env (i+n))) := by
    simp only [List.map_map]
    congr 1
    funext t
    exact NTerm.evalRename t (fun i=>i+n) env
  rw [h]

theorem Guard.shiftFalse (g : Guard) (n : Nat) :
    (g.shift n).falseLit=g.falseLit.rename (fun i=>i+n) := rfl

theorem Guard.shiftFalse3 (gs : List Guard) :
    (((gs.map Guard.falseLit).map (Formula.rename Nat.succ)).map (Formula.rename Nat.succ)).map (Formula.rename Nat.succ)=
    (gs.map (fun g=>g.shift 3)).map Guard.falseLit := by
  simp only [List.map_map]
  congr 1
  funext g
  change ((g.falseLit.rename Nat.succ).rename Nat.succ).rename Nat.succ=(g.shift 3).falseLit
  rw [Formula.rename_comp,Formula.rename_comp,Guard.shiftFalse]
  rfl

/-- Backwards closure with a finite list of arithmetic graph guards.
Each guard is retained in the literal sequent; no assumed object-model
truth or source formula proof is omitted. -/
def backwardGraphGuarded (i step src dst : Nat) (as bs : List NTerm) (gs : List Guard)
    (hB : B.operator i=configOperator i step) (hi : i<B.operators.length)
    (h : ∀ env c d l, (∀ g∈gs,g.holds truth env) → truth src (as.map (NTerm.eval env)++[c])=true →
      truth step [d,c,l]=true → truth dst (bs.map (NTerm.eval env)++[d])=true) :
    StandardProof B truth ((graphOK i dst bs).neg::graphOK i src as::gs.map Guard.falseLit) := by
  refine .weaken ?_ (StandardProof.all ((graphOK i dst bs).neg::gs.map Guard.falseLit)
    (.disj (.arith src ((as.map (NTerm.rename Nat.succ))++[.var 0]) false) (.row i (.var 0) true)) ?_)
  · simp only [Sequent.Sub,List.mem_cons,graphOK]; grind
  · apply mergeDisj
    apply StandardProof.closure _ i (.var 0) hi
    rw [hB]
    apply StandardProof.all _ _
    apply StandardProof.all _ _
    apply mergeDisj
    let sh (xs : List NTerm) := xs.map (NTerm.rename (fun n=>n+3))
    have he : ∀ xs : List NTerm, ((xs.map (NTerm.rename Nat.succ)).map (NTerm.rename Nat.succ)).map (NTerm.rename Nat.succ)=sh xs := by
      intro xs
      simp only [sh,List.map_map]
      congr 1
      funext t
      simp only [Function.comp_def,NTerm.rename_comp]
    simp only [List.map_cons,Formula.neg_rename,graphOK_shift,Formula.rename,List.map_append,NTerm.rename,he]
    rw [Guard.shiftFalse3]
    let P := Formula.row i (.var 0) true
    let S := Formula.arith step [.var 0,.var 2,.var 1] false
    let R := Formula.arith src (sh as++[.var 2]) false
    let gs' := (gs.map (fun g=>g.shift 3)).map Guard.falseLit
    change StandardProof B truth (P::S::R::(graphOK i dst (sh bs)).neg::gs')
    let Γ : Sequent := P::S::R::gs'
    have e : StandardProof B truth ((graphOK i dst (sh bs)).neg::Γ) := by
      rw [graphBad]
      apply StandardProof.ex _ _ (.var 0)
      rw [graphBadBodyAt]
      apply StandardProof.conj
      · let D := Formula.arith dst (sh bs++[.var 0]) true
        have d : StandardProof B truth (D::S::R::gs') := by
          apply StandardProof.arithmeticClause
          · intro q hq
            simp only [List.mem_cons] at hq
            rcases hq with rfl|rfl|rfl|hq
            · trivial
            · trivial
            · trivial
            · obtain ⟨g,hg,rfl⟩:=List.mem_map.mp hq
              trivial
          · intro e
            have hmap (xs : List NTerm) : (sh xs).map (NTerm.eval e)=xs.map (NTerm.eval (fun n=>e (n+3))) := by
              simp only [sh,List.map_map]
              congr 1
              funext t
              exact NTerm.evalRename t (fun n=>n+3) e
            by_cases hg : ∀ g∈gs,g.holds truth (fun n=>e (n+3))
            · by_cases hs : truth step [e 0,e 2,e 1]=true
              · by_cases hr : truth src (as.map (NTerm.eval (fun n=>e (n+3)))++[e 2])=true
                · refine ⟨dst,sh bs++[.var 0],true,by exact List.mem_cons_self,?_⟩
                  rw [List.map_append,hmap]
                  exact h _ _ _ _ hg hr hs
                · refine ⟨src,sh as++[.var 2],false,by exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),?_⟩
                  rw [List.map_append,hmap]
                  cases er:truth src (as.map (NTerm.eval (fun n=>e (n+3)))++[e 2]) <;> simp_all [NTerm.eval]
              · refine ⟨step,[.var 0,.var 2,.var 1],false,by exact List.mem_cons_of_mem _ List.mem_cons_self,?_⟩
                change truth step [e 0,e 2,e 1]=false
                cases er:truth step [e 0,e 2,e 1] <;> simp_all
            · classical
              have hfail : ∃ g∈gs,¬g.holds truth (fun n=>e (n+3)) := by
                by_cases hno : ∃ g∈gs,¬g.holds truth (fun n=>e (n+3))
                · exact hno
                · exact False.elim (hg (fun g hm=>Classical.byContradiction (fun hn=>hno ⟨g,hm,hn⟩)))
              obtain ⟨g,hm,hbad⟩:=hfail
              let g' := g.shift 3
              have hm' : g'.falseLit∈gs' := List.mem_map.mpr ⟨g',List.mem_map.mpr ⟨g,hm,rfl⟩,rfl⟩
              have hn' : ¬g'.holds truth e := fun hyes=>hbad ((Guard.shiftHold _ _ _ _).mp hyes)
              refine ⟨g'.symbol,g'.args,!g'.sign,?_,?_⟩
              · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm'))
              · unfold Guard.holds at hn'
                cases hb:g'.sign <;> cases er:truth g'.symbol (g'.args.map (NTerm.eval e)) <;> simp [hb,er] at hn' ⊢
        exact .weaken (by simp only [Sequent.Sub,List.mem_cons,D,Γ]; grind) d
      · exact .weaken (by simp only [Sequent.Sub,List.mem_cons,List.not_mem_nil,or_false,P,Γ,Formula.neg]; grind) (.identity P.neg)
    exact .weaken (by simp only [Sequent.Sub,List.mem_cons,Γ]; grind) e
#print axioms backwardGraphGuarded
end ParameterFreeReaders.Buchholz.ID.Candidates
