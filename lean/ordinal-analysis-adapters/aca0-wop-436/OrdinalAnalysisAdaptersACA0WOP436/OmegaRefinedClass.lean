import OrdinalAnalysisAdaptersACA0WOP436.OmegaMinimumClass

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 500000
namespace L2Logic.OmegaExponent
open L2Logic.L2 L2Logic.ACA0.Context L2Logic.Arithmetized L2Logic.Arithmetized.Relation L2Logic.Arithmetized.Trajectory
open PALogic.Spec.PA PALogic.PRRepresentation Aperture.Bridge
open ParameterFreeReaders.PackedWords WordModel
variable {T:L2Logic.L2.Form→Prop}{Γ:List L2.Form}

theorem eqOfTwoNotLt (a b:Term)(ab:D T Γ (.neg (.lt a b)))(ba:D T Γ (.neg (.lt b a))):D T Γ (.eq a b) := by
  have tri:D T Γ (.or (.eq a b) (.or (.lt a b) (.lt b a))):=lift (compareTotal a b)
  apply mp ((under T Γ).or_elim ((under T Γ).imp_id _) ?_) tri
  exact (under T Γ).or_elim (mp ((under T Γ).ex_falso _ _) ab) (mp ((under T Γ).ex_falso _ _) ba)

theorem ltOfNotReverseAndNe (a b:Term)(ba:D T Γ (.neg (.lt b a)))(ne:D T Γ (.neg (.eq a b))):D T Γ (.lt a b) := by
  have tri:D T Γ (.or (.eq a b) (.or (.lt a b) (.lt b a))):=lift (compareTotal a b)
  exact mp ((under T Γ).or_elim (mp ((under T Γ).ex_falso _ _) ne)
    ((under T Γ).or_elim ((under T Γ).imp_id _) (mp ((under T Γ).ex_falso _ _) ba))) tri

theorem minimalHeadGraph (A:Nat)(w p k e n:Term)
    (lin:D T Γ linearF)
    (min:D T Γ ((minimumBody (badBound A) baseCmp).compile (fun _=>e)))
    (bad:D T Γ ((badClass A).compile (v3 p k e)))
    (mem:D T Γ ((boundedClass A).compile (v4 w p k e)))
    (lw:D T Γ (graph lengthPR (fun _=>w) n)):
    D T Γ (graph entryPR (v2 k w) e) := by
  apply withGraphValue entryPR (v2 k w) _ []
  intro f _ gf
  let Δ:=Γ++[graph entryPR (v2 k w) (.var f)]
  have ex:∀ g∈Γ,g∈Δ:=fun g hg=>List.mem_append_left _ hg
  exact graphEqOutput entryPR (v2 k w) (minimalClassHead A w p k e n (.var f)
    (weaken lin ex) (weaken min ex) (weaken bad ex) (weaken mem ex) (weaken lw ex) gf) gf

theorem sameLeastRun (A:Nat)(u v p k e j i m n:Term)
    (lin:D T Γ linearF)
    (min:D T Γ ((minimumBody (badBound A) baseCmp).compile (fun _=>e)))
    (bad:D T Γ ((badClass A).compile (v3 p k e)))
    (count:D T Γ ((countLeastBody A).compile (v4 j p k e)))
    (cu:D T Γ ((boundedClass A).compile (v4 u p k e)))
    (cv:D T Γ ((boundedClass A).compile (v4 v p k e)))
    (lu:D T Γ (graph lengthPR (fun _=>u) m))(lv:D T Γ (graph lengthPR (fun _=>v) n))
    (ru:D T Γ (graph runEndProgram (v3 u k e) i))(rv:D T Γ (graph runEndProgram (v3 v k e) j))
    (lex:D T Γ (wordLess.compile (v2 u v))):
    D T Γ (.eq i j) := by
  have hu:=minimalHeadGraph A u p k e m lin min bad cu lu
  have hv:=minimalHeadGraph A v p k e n lin min bad cv lv
  have ku:=classLive A u p k e m lin bad cu lu
  have kv:=classLive A v p k e n lin bad cv lv
  have common:=prefixTrans k u p v (classPrefixEq A u p k e cu) (prefixSymm k v p (classPrefixEq A v p k e cv))
  have hi:=runEndpointMonotone u v k m n i j e lin (classValidWord A u p k e cu) (classValidWord A v p k e cv)
    lu lv ru rv hu hv ku kv common lex
  have hj:=countAtLeast A j i p k e u count cu ru
  exact eqOfTwoNotLt i j hj hi

theorem leastRunLive (A:Nat)(w p k e j n:Term)
    (lin:D T Γ linearF)
    (min:D T Γ ((minimumBody (badBound A) baseCmp).compile (fun _=>e)))
    (bad:D T Γ ((badClass A).compile (v3 p k e)))
    (count:D T Γ ((countLeastBody A).compile (v4 j p k e)))
    (mem:D T Γ ((boundedClass A).compile (v4 w p k e)))
    (lw:D T Γ (graph lengthPR (fun _=>w) n))
    (rw':D T Γ (graph runEndProgram (v3 w k e) j)):
    D T Γ (.lt j n) := by
  have live:=classLive A w p k e n lin bad mem lw
  have le:=runBoundSource w k e n j lw rw' live
  apply ltOfNotReverseAndNe j n le
  have badEq:D T Γ (.imp (.eq j n) (.eq (.succ .zero) .zero)):=by
    apply introImp
    let Δ:=Γ++[L2.Form.eq j n]
    have ex:∀ f∈Γ,f∈Δ:=fun f hf=>List.mem_append_left _ hf
    have eq:D T Δ (.eq j n):=hyp (by simp [Δ])
    have lw':=graphEqOutput lengthPR (fun _=>w) (eqSymm eq) (weaken lw ex)
    let goal:=L2.Form.eq (.succ .zero) .zero
    apply withBadSmaller A w p k e goal (weaken bad ex) (weaken mem ex)
    intro Θ v ex2 cv lex
    have ex3:∀ f∈Γ,f∈Θ:=fun f hf=>ex2 f (ex f hf)
    apply withGraphValue lengthPR (fun _=>v) goal []
    intro m _ lv
    let Ω:=Θ++[graph lengthPR (fun _=>v) (.var m)]
    have ex4:∀ f∈Θ,f∈Ω:=fun f hf=>List.mem_append_left _ hf
    apply withGraphValue runEndProgram (v3 v k e) goal []
    intro i _ rv
    let Ψ:=Ω++[graph runEndProgram (v3 v k e) (.var i)]
    have ex5:∀ f∈Ω,f∈Ψ:=fun f hf=>List.mem_append_left _ hf
    have ex6:∀ f∈Θ,f∈Ψ:=fun f hf=>ex5 f (ex4 f hf)
    have ex7:∀ f∈Γ,f∈Ψ:=fun f hf=>ex6 f (ex3 f hf)
    have lin':=weaken lin ex7
    have min':=weaken min ex7
    have bad':=weaken bad ex7
    have cv':=weaken cv ex6
    have mem':=weaken mem ex7
    have lv':=weaken lv ex5
    have lw'':=weaken lw' (fun f hf=>ex6 f (ex2 f hf))
    have rw'':=weaken rw' ex7
    have lex':=weaken lex ex6
    have same:=sameLeastRun A v w p k e j (.var i) (.var m) j lin' min' bad' (weaken count ex7)
      cv' mem' lv' lw'' rv rw'' lex'
    have rv':=graphEqOutput runEndProgram (v3 v k e) same rv
    have common:=prefixTrans k v p w (classPrefixEq A v p k e cv') (prefixSymm k w p (classPrefixEq A w p k e mem'))
    have prefj:=sharedRunPrefix v w k j (.var m) j j j e common lv' lw'' rv' rw'' (notLtSelf j) (notLtSelf j)
    have long:=runBoundSource v k e (.var m) j lv' rv' (classLive A v p k e (.var m) lin' bad' cv' lv')
    exact noSmallerAtEnd v w j (.var m) goal lin' (classValidWord A v p k e cv') lv' lw'' prefj long lex'
  exact mp ((under T Γ).contrapos badEq) (lift (.ax (.pa1 .zero)))

#print axioms minimalHeadGraph
#print axioms sameLeastRun
#print axioms leastRunLive
end L2Logic.OmegaExponent
