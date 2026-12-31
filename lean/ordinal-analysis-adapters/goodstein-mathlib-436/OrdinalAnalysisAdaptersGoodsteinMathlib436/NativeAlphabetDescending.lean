import OrdinalAnalysisAdaptersGoodsteinMathlib436.NativeAlphabetLeastIntro
import OrdinalAnalysisAdaptersGoodsteinMathlib436.NativeAlphabetInitialBadSource
import L2Logic.RelationScope

set_option autoImplicit false
set_option warningAsError true
namespace OrdinalProperties.Goodstein.Coded
open L2Logic.L2 L2Logic.Arithmetized L2Logic.Arithmetized.Relation L2Logic.ACA0.Context
open PALogic.Spec.PA PALogic.PRRepresentation Aperture.Bridge
open BeeperPA.Ordinal.Coding
variable {T:L2Logic.L2.Form→Prop}{Γ:List L2Logic.L2.Form}

def alphabetMemberRel (X:Nat):Relation 2:=.and (.mem X (.proj 0)) (.check (projectPR domainCode (v2 (1:Fin 2) 0)))
def descendingRel (X:Nat):Relation 1:=
  .all (.imp (alphabetMemberRel X) (.ex (initialLowerRel X)))

theorem alphabetMemberRead (X:Nat)(a j:Term):
    D T Γ ((alphabetMemberRel X).compile (v2 a j))↔D T Γ (alphabetMember X j a):=by
  let ts:=v2 a j
  let P:=(Relation.mem X (.proj 0)).compile ts
  let Q:=(Relation.check (projectPR domainCode (v2 (1:Fin 2) 0))).compile ts
  change D T Γ (.and P Q)↔_
  let H:=under T Γ
  have pp:=projectMemRead (T:=T) (Γ:=Γ) X (0:Fin 2) ts
  have qq:=projectCheckRead (T:=T) (Γ:=Γ) domainCode (v2 (1:Fin 2) 0) ts
  rw [mapArgs2] at qq
  constructor
  · intro d
    exact H.and_intro (pp.mp (mp (H.and_left _ _) d)) (qq.mp (mp (H.and_right _ _) d))
  · intro h
    exact H.and_intro (pp.mpr (mp (H.and_left _ _) h)) (qq.mpr (mp (H.and_right _ _) h))

theorem descendingRead (X:Nat)(b j:Term)(d:D T Γ ((descendingRel X).compile (fun _=>j)))
    (member:D T Γ (alphabetMember X j b)):
    D T Γ ((Relation.ex (initialLowerRel X)).compile (v2 b j)):=by
  have h:=allCompileElim (.imp (alphabetMemberRel X) (.ex (initialLowerRel X))) (fun _=>j) b d
  have eq:Fin.cases b (fun _ : Fin 1=>j)=v2 b j:=by
    funext i;exact Fin.cases rfl (fun k=>Fin.cases rfl (fun t=>Fin.elim0 t) k) i
  rw [eq] at h
  exact mp h ((alphabetMemberRead X b j).mpr member)

theorem noLeastDescends (X:Nat)(j:Term)
    (j0:0∉j.vars)(j1:1∉j.vars)(fresh1:∀ f∈Γ,1∉f.freeNumVars)
    (no:D T Γ (.neg (alphabetLeast X j))):
    D T Γ ((descendingRel X).compile (fun _=>j)):=by
  let A:=alphabetMemberRel X
  let B:=Relation.ex (initialLowerRel X)
  change D T Γ ((Relation.all (.imp A B)).compile (fun _=>j))
  apply allCompileIntroFresh (.imp A B) (fun _=>j) (1::boundNums (alphabetLeastBody X j))
  intro a ha _ _
  have a1:a≠1:=fun h=>ha (by simp [h])
  have aSafe:a∉boundNums (alphabetLeastBody X j):=fun h=>ha (by simp [h])
  let ts:=v2 (.var a) j
  have eq:Fin.cases (.var a) (fun _ : Fin 1=>j)=ts:=by
    funext i;exact Fin.cases rfl (fun k=>Fin.cases rfl (fun t=>Fin.elim0 t) k) i
  rw [eq]
  change D T Γ (.imp (A.compile ts) (B.compile ts))
  apply introImp
  let Δ:=Γ++[A.compile ts]
  let G:=B.compile ts
  have ext:∀ f∈Γ,f∈Δ:=fun f h=>List.mem_append_left _ h
  have mem:D T Δ (alphabetMember X j (.var a)):=(alphabetMemberRead X (.var a) j).mp (hyp (by simp [Δ,A,ts]))
  apply mp ((under T Δ).clavius G)
  apply introImp
  let Ξ:=Δ++[.neg G]
  have ex2:∀ f∈Δ,f∈Ξ:=fun f h=>List.mem_append_left _ h
  have ex3:∀ f∈Γ,f∈Ξ:=fun f h=>ex2 f (ext f h)
  have tf:∀ i,1∉(ts i).vars:=by
    have hl:1∉(Term.var a).vars:=by simp [Term.vars,Ne.symm a1]
    intro i;exact Fin.cases hl (fun k=>Fin.cases j1 (fun t=>Fin.elim0 t) k) i
  have fr:∀ f∈Ξ,1∉f.freeNumVars:=by
    intro f hf
    rcases List.mem_append.mp hf with hf|hf
    · rcases List.mem_append.mp hf with hf|hf
      · exact fresh1 f hf
      · have e:f=A.compile ts:=by simpa using hf
        subst f
        intro h;obtain ⟨i,hi⟩:=compile_numScope A ts 1 h;exact tf i hi
    · have e:f=.neg G:=by simpa using hf
      subst f
      intro h;obtain ⟨i,hi⟩:=compile_numScope B ts 1 h;exact tf i hi
  have pref:D T Ξ (alphabetPrefix X j (.var a) 1):=by
    apply gen0 _ fr
    apply introImp
    let Ω:=Ξ++[alphabetMember X j (.var 1)]
    have ex4:∀ f∈Ξ,f∈Ω:=fun f h=>List.mem_append_left _ h
    have m:D T Ω (alphabetMember X j (.var 1)):=hyp (by simp [Ω])
    let L:=graph rawLess (v2 (.var 1) (.var a)) (.num 1)
    have d:D T Ω (.imp L G):=by
      apply introImp
      let Ψ:=Ω++[L]
      have ext5:∀ f∈Ω,f∈Ψ:=fun f h=>List.mem_append_left _ h
      have l:D T Ψ L:=hyp (by simp [Ψ])
      exact existsCompileIntro (initialLowerRel X) ts (.var 1)
        ((initialLowerRead X (.var 1) (.var a) j).mpr ⟨weaken m ext5,l⟩)
    have ng:D T Ξ (.neg G):=hyp (by simp [Ξ])
    exact mp ((under T Ω).contrapos d) (weaken ng ex4)
  have least:=alphabetLeastIntro X a j j0 a1 fr (safeVarOfNoBind 0 a _ aSafe) (weaken mem ex2) pref
  exact mp (mp ((under T Ξ).ex_falso _ _) (weaken no ex3)) least

#print axioms descendingRead
#print axioms noLeastDescends
end OrdinalProperties.Goodstein.Coded
