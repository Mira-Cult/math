import OrdinalAnalysisAdaptersACA0WOP436.OmegaRefinedClass

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 500000
namespace L2Logic.OmegaExponent
open L2Logic.L2 L2Logic.ACA0.Context L2Logic.Arithmetized L2Logic.Arithmetized.Relation L2Logic.Arithmetized.Trajectory
open PALogic.Spec.PA PALogic.PRRepresentation Aperture.Bridge
open ParameterFreeReaders.PackedWords WordModel
variable {T:L2Logic.L2.Form→Prop}{Γ:List L2.Form}

theorem refinedToOld (A:Nat)(v w p k e j f m:Term)
    (cw:D T Γ ((boundedClass A).compile (v4 w p k e)))
    (cv:D T Γ ((boundedClass A).compile (v4 v w j f)))
    (lv:D T Γ (graph lengthPR (fun _=>v) m))
    (kw:D T Γ (graph entryPR (v2 k w) e))
    (kj:D T Γ (.lt k j)):
    D T Γ ((boundedClass A).compile (v4 v p k e)) := by
  have pr:=classPrefixEq A v w j f cv
  have pref:=prefixTrans k v w p (prefixRestrictLt k j v w pr kj) (classPrefixEq A w p k e cw)
  have longj:=classLength A v w j f m cv lv
  have longk:D T Γ (.neg (.lt m k)):=by
    apply mp ((under T Γ).contrapos ?_) longj
    apply introImp
    let Δ:=Γ++[L2.Form.lt m k]
    have ex:∀ g∈Γ,g∈Δ:=fun g hg=>List.mem_append_left _ hg
    exact ltTrans (hyp (by simp)) (weaken kj ex)
  apply classIntro A v p k e m (classMember A v w j f cv) (classValidWord A v w j f cv)
    pref lv longk
  intro Δ a ex _ ga
  exact (under T Δ).or_inl (prefixEqAt j v w k a e (weaken pr ex) (weaken kj ex) ga (weaken kw ex))

theorem refinedRunEqual (A:Nat)(v w p k e j f m i:Term)
    (lin:D T Γ linearF)
    (de:D T Γ (.mem e 1))(df:D T Γ (.mem f 1))(fe:D T Γ (orderedPair f e))
    (count:D T Γ ((countLeastBody A).compile (v4 j p k e)))
    (old:D T Γ ((boundedClass A).compile (v4 v p k e)))
    (new:D T Γ ((boundedClass A).compile (v4 v w j f)))
    (lv:D T Γ (graph lengthPR (fun _=>v) m))
    (rv:D T Γ (graph runEndProgram (v3 v k e) i))
    (kj:D T Γ (.lt k j)):
    D T Γ (.eq i j) := by
  have ge:=countAtLeast A j i p k e v count old rv
  apply eqOfTwoNotLt i j ge
  have bad:D T Γ (.imp (.lt j i) (.eq (.succ .zero) .zero)):=by
    apply introImp
    let Δ:=Γ++[L2.Form.lt j i]
    have ex:∀ g∈Γ,g∈Δ:=fun g hg=>List.mem_append_left _ hg
    have ji:D T Δ (.lt j i):=hyp (by simp [Δ])
    let goal:=L2.Form.eq (.succ .zero) .zero
    apply withGraphValue entryPR (v2 j v) goal []
    intro a _ ga
    let Ψ:=Δ++[graph entryPR (v2 j v) (.var a)]
    have ex2:∀ g∈Δ,g∈Ψ:=fun g hg=>List.mem_append_left _ hg
    have ex3:∀ g∈Γ,g∈Ψ:=fun g hg=>ex2 g (ex g hg)
    have h:=runPrefixSource v k e m i j (.var a) (weaken lv ex3) (weaken rv ex3)
      ga (notLtReverse (weaken kj ex3)) (weaken ji ex2)
    have ga':=graphEqOutput entryPR (v2 j v) h.2 ga
    have weak:=classHeadBound A v w j f m e (weaken new ex3) (weaken lv ex3) ga' h.1
    have lin':=weaken lin ex3
    have de':=weaken de ex3
    have df':=weaken df ex3
    have fe':=weaken fe ex3
    have no:=linearIrrefl e lin' de'
    apply mp ((under T Ψ).or_elim ?_ ?_) weak
    · apply introImp
      let Ω:=Ψ++[L2.Form.eq e f]
      have ex4:∀ g∈Ψ,g∈Ω:=fun g hg=>List.mem_append_left _ hg
      have eq:D T Ω (.eq e f):=hyp (by simp [Ω])
      exact mp (mp ((under T Ω).ex_falso _ goal) (weaken no ex4)) (orderAtEq (weaken fe' ex4) (eqSymm eq) (eqRefl _))
    · apply introImp
      let Ω:=Ψ++[orderedPair e f]
      have ex4:∀ g∈Ψ,g∈Ω:=fun g hg=>List.mem_append_left _ hg
      have ef:D T Ω (orderedPair e f):=hyp (by simp [Ω])
      exact mp (mp ((under T Ω).ex_falso _ goal) (weaken no ex4))
        (linearTrans e f e (weaken lin' ex4) (weaken de' ex4) (weaken df' ex4) (weaken de' ex4) ef (weaken fe' ex4))
  exact mp ((under T Γ).contrapos bad) (lift (.ax (.pa1 .zero)))

theorem refinedSmaller (A:Nat)(u v w p k e j f m n i:Term)
    (lin:D T Γ linearF)(df:D T Γ (.mem f 1))
    (min:D T Γ ((minimumBody (badBound A) baseCmp).compile (fun _=>e)))
    (bad:D T Γ ((badClass A).compile (v3 p k e)))
    (count:D T Γ ((countLeastBody A).compile (v4 j p k e)))
    (cu:D T Γ ((boundedClass A).compile (v4 u p k e)))
    (cv:D T Γ ((boundedClass A).compile (v4 v p k e)))
    (nv:D T Γ ((boundedClass A).compile (v4 v w j f)))
    (lu:D T Γ (graph lengthPR (fun _=>u) m))(lv:D T Γ (graph lengthPR (fun _=>v) n))
    (ru:D T Γ (graph runEndProgram (v3 u k e) i))(rv:D T Γ (graph runEndProgram (v3 v k e) j))
    (lex:D T Γ (wordLess.compile (v2 u v))):
    D T Γ ((boundedClass A).compile (v4 u w j f)) := by
  have eq:=sameLeastRun A u v p k e j i m n lin min bad count cu cv lu lv ru rv lex
  have ru':=graphEqOutput runEndProgram (v3 u k e) eq ru
  have ulive:=classLive A u p k e m lin bad cu lu
  have oldpref:=prefixTrans k u p v (classPrefixEq A u p k e cu) (prefixSymm k v p (classPrefixEq A v p k e cv))
  have shared:=sharedRunPrefix u v k j m n j j e oldpref lu lv ru' rv (notLtSelf j) (notLtSelf j)
  have newpref:=prefixTrans j u v w shared (classPrefixEq A v w j f nv)
  have long:=runBoundSource u k e m j lu ru' ulive
  apply classIntro A u w j f m (classMember A u p k e cu) (classValidWord A u p k e cu) newpref lu long
  intro Δ a ex live ga
  let goal:=L2.Form.or (.eq a f) (orderedPair a f)
  apply withGraphValue entryPR (v2 j v) goal []
  intro b _ gb
  let Ψ:=Δ++[graph entryPR (v2 j v) (.var b)]
  have ex2:∀ g∈Δ,g∈Ψ:=fun g hg=>List.mem_append_left _ hg
  have ex3:∀ g∈Γ,g∈Ψ:=fun g hg=>ex2 g (ex g hg)
  have lin':=weaken lin ex3
  have cu':=weaken cu ex3
  have cv':=weaken cv ex3
  have lu':=weaken lu ex3
  have lv':=weaken lv ex3
  have lvn:=leastRunLive A v p k e j n lin' (weaken min ex3) (weaken bad ex3) (weaken count ex3) cv' lv' (weaken rv ex3)
  have ab:=commonPrefixHead u v j m n a (.var b) lin' (classValidWord A u p k e cu')
    lu' lv' (weaken shared ex3) (weaken lex ex3) (weaken live ex2) (weaken ga ex2) gb
  have bf:=classHeadBound A v w j f n (.var b) (weaken nv ex3) lv' gb lvn
  have da:=validEntry u j m a (classValidWord A u p k e cu') lu' (weaken ga ex2) (weaken live ex2)
  have db:=validEntry v j n (.var b) (classValidWord A v p k e cv') lv' gb lvn
  exact weakTrans a (.var b) f lin' da db (weaken df ex3) ab bf

theorem refinedBadClass (A:Nat)(w p k e j f n:Term)
    (lin:D T Γ linearF)
    (min:D T Γ ((minimumBody (badBound A) baseCmp).compile (fun _=>e)))
    (bad:D T Γ ((badClass A).compile (v3 p k e)))
    (count:D T Γ ((countLeastBody A).compile (v4 j p k e)))
    (mem:D T Γ ((boundedClass A).compile (v4 w p k e)))
    (lw:D T Γ (graph lengthPR (fun _=>w) n))
    (rw':D T Γ (graph runEndProgram (v3 w k e) j))
    (gf:D T Γ (graph entryPR (v2 j w) f)):
    D T Γ ((badClass A).compile (v3 w j f)) := by
  have live:=leastRunLive A w p k e j n lin min bad count mem lw rw'
  have klive:=classLive A w p k e n lin bad mem lw
  have kw:=minimalHeadGraph A w p k e n lin min bad mem lw
  have kj:=runPositiveSource w k e n j lw kw rw' klive
  have fe:=runNextSmaller w k j n e f (classValidWord A w p k e mem) lw rw' kw gf klive live
  have df:=validEntry w j n f (classValidWord A w p k e mem) lw gf live
  have de:=validEntry w k n e (classValidWord A w p k e mem) lw kw klive
  have self:D T Γ ((boundedClass A).compile (v4 w w j f)):=by
    apply classIntro A w w j f n (classMember A w p k e mem) (classValidWord A w p k e mem)
      (prefixRefl j w) lw (notLtReverse live)
    intro Δ a ex _ ga
    exact (under T Δ).or_inl (compileFunctional entryPR Δ (v2 j w) a f ga (weaken gf ex))
  apply classBadIntro A w w j f self
  intro Δ v ex nv
  let goal:=(Relation.ex (classDescBody A)).compile (v4 v w j f)
  apply withGraphValue lengthPR (fun _=>v) goal []
  intro m _ lv
  let Ψ:=Δ++[graph lengthPR (fun _=>v) (.var m)]
  have ex2:∀ g∈Δ,g∈Ψ:=fun g hg=>List.mem_append_left _ hg
  have ex3:∀ g∈Γ,g∈Ψ:=fun g hg=>ex2 g (ex g hg)
  have old:=refinedToOld A v w p k e j f (.var m) (weaken mem ex3) (weaken nv ex2) lv (weaken kw ex3) (weaken kj ex3)
  apply withGraphValue runEndProgram (v3 v k e) goal []
  intro i _ rv
  let Θ:=Ψ++[graph runEndProgram (v3 v k e) (.var i)]
  have ex4:∀ g∈Ψ,g∈Θ:=fun g hg=>List.mem_append_left _ hg
  have ex5:∀ g∈Γ,g∈Θ:=fun g hg=>ex4 g (ex3 g hg)
  have eq:=refinedRunEqual A v w p k e j f (.var m) (.var i) (weaken lin ex5)
    (weaken de ex5) (weaken df ex5) (weaken fe ex5) (weaken count ex5) (weaken old ex4)
    (weaken nv (fun g hg=>ex4 g (ex2 g hg))) (weaken lv ex4) rv (weaken kj ex5)
  have rv':=graphEqOutput runEndProgram (v3 v k e) eq rv
  apply withBadSmaller A v p k e goal (weaken bad ex5) (weaken old ex4)
  intro Ω u ex6 cu lex
  apply withGraphValue lengthPR (fun _=>u) goal []
  intro l _ lu
  let Φ:=Ω++[graph lengthPR (fun _=>u) (.var l)]
  have ex7:∀ g∈Ω,g∈Φ:=fun g hg=>List.mem_append_left _ hg
  apply withGraphValue runEndProgram (v3 u k e) goal []
  intro q _ ru
  let Χ:=Φ++[graph runEndProgram (v3 u k e) (.var q)]
  have ex8:∀ g∈Φ,g∈Χ:=fun g hg=>List.mem_append_left _ hg
  have ex9:∀ g∈Ω,g∈Χ:=fun g hg=>ex8 g (ex7 g hg)
  have ex10:∀ g∈Θ,g∈Χ:=fun g hg=>ex9 g (ex6 g hg)
  have ex11:∀ g∈Γ,g∈Χ:=fun g hg=>ex10 g (ex5 g hg)
  have ref:=refinedSmaller A u v w p k e j f (.var l) (.var m) (.var q)
    (weaken lin ex11) (weaken df ex11) (weaken min ex11) (weaken bad ex11) (weaken count ex11)
    (weaken cu ex9) (weaken old (fun g hg=>ex10 g (ex4 g hg)))
    (weaken nv (fun g hg=>ex10 g (ex4 g (ex2 g hg))))
    (weaken lu ex8) (weaken lv (fun g hg=>ex10 g (ex4 g hg))) ru (weaken rv' ex10) (weaken lex ex9)
  exact classDescIntro A u v w j f ref (weaken lex ex9)

#print axioms refinedToOld
#print axioms refinedRunEqual
#print axioms refinedSmaller
#print axioms refinedBadClass
end L2Logic.OmegaExponent
