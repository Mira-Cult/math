import OrdinalAnalysisAdaptersACA0WOP436.OmegaLexWitness

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 500000
namespace L2Logic.OmegaExponent
open L2Logic.L2 L2Logic.ACA0.Context L2Logic.Arithmetized L2Logic.Arithmetized.Relation L2Logic.Arithmetized.Trajectory
open PALogic.Spec.PA PALogic.PRRepresentation Aperture.Bridge Aperture.Code
open ParameterFreeReaders.PackedWords
variable {T:L2Logic.L2.Form→Prop}{Γ:List L2.Form}

theorem firstDiffHead (u v k j m a b c d:Term)
    (lin:D T Γ linearF)(ok:D T Γ (validWord.compile (fun _=>u)))
    (lu:D T Γ (graph lengthPR (fun _=>u) m))
    (common:D T Γ (prefixEq.compile (v3 k u v)))
    (p:D T Γ (prefixEq.compile (v3 j u v)))
    (cmp:D T Γ (orderedPair c d))
    (jl:D T Γ (.lt j m))
    (ga:D T Γ (graph entryPR (v2 k u) a))
    (gb:D T Γ (graph entryPR (v2 k v) b))
    (gc:D T Γ (graph entryPR (v2 j u) c))
    (gd:D T Γ (graph entryPR (v2 j v) d)):
    D T Γ (.or (.eq a b) (orderedPair a b)) := by
  let goal:=L2.Form.or (.eq a b) (orderedPair a b)
  have choices:D T Γ (.or (.eq j k) (.or (.lt j k) (.lt k j))):=lift (compareTotal j k)
  apply mp ((under T Γ).or_elim ?_ ?_) choices
  · apply introImp
    let Δ:=Γ++[L2.Form.eq j k]
    have ext:∀ f∈Γ,f∈Δ:=fun f hf=>List.mem_append_left _ hf
    have e:D T Δ (.eq j k):=hyp (by simp [Δ])
    have gc' := graphEqArgs entryPR (v2 j u) (v2 k u) c
      (fun i=>Fin.cases e (fun l=>Fin.cases (eqRefl _) (fun z=>Fin.elim0 z) l) i) (weaken gc ext)
    have gd' := graphEqArgs entryPR (v2 j v) (v2 k v) d
      (fun i=>Fin.cases e (fun l=>Fin.cases (eqRefl _) (fun z=>Fin.elim0 z) l) i) (weaken gd ext)
    have ec:=compileFunctional entryPR Δ (v2 k u) c a gc' (weaken ga ext)
    have ed:=compileFunctional entryPR Δ (v2 k v) d b gd' (weaken gb ext)
    exact (under T Δ).or_inr (orderAtEq (weaken cmp ext) ec ed)
  · apply (under T Γ).or_elim
    · apply introImp
      let Δ:=Γ++[L2.Form.lt j k]
      have ext:∀ f∈Γ,f∈Δ:=fun f hf=>List.mem_append_left _ hf
      have lt:D T Δ (.lt j k):=hyp (by simp [Δ])
      have eq:=prefixEqAt k u v j c d (weaken common ext) lt (weaken gc ext) (weaken gd ext)
      have self:=orderAtEq (weaken cmp ext) (eqRefl c) (eqSymm eq)
      have mem:=validEntry u j m c (weaken ok ext) (weaken lu ext) (weaken gc ext) (weaken jl ext)
      have no:=linearIrrefl c (weaken lin ext) mem
      exact mp (mp ((under T Δ).ex_falso _ goal) no) self
    · apply introImp
      let Δ:=Γ++[L2.Form.lt k j]
      have ext:∀ f∈Γ,f∈Δ:=fun f hf=>List.mem_append_left _ hf
      exact (under T Δ).or_inl (prefixEqAt j u v k a b (weaken p ext) (hyp (by simp [Δ])) (weaken ga ext) (weaken gb ext))

/-- At the first still-unread index of a common prefix, lexicographic
descent forces weak descent of exponents. This is the local stabilization
inequality in the original source language, not a statement about
standard finite lists. -/
theorem commonPrefixHead (u v k m n a b:Term)
    (lin:D T Γ linearF)(ok:D T Γ (validWord.compile (fun _=>u)))
    (lu:D T Γ (graph lengthPR (fun _=>u) m))
    (lv:D T Γ (graph lengthPR (fun _=>v) n))
    (common:D T Γ (prefixEq.compile (v3 k u v)))
    (lex:D T Γ (wordLess.compile (v2 u v)))
    (live:D T Γ (.lt k m))
    (ga:D T Γ (graph entryPR (v2 k u) a))
    (gb:D T Γ (graph entryPR (v2 k v) b)):
    D T Γ (.or (.eq a b) (orderedPair a b)) := by
  change D T Γ (.or (properPrefix.compile (v2 u v)) (firstDifference.compile (v2 u v))) at lex
  apply mp ((under T Γ).or_elim ?_ ?_) lex
  · apply introImp
    let Δ:=Γ++[properPrefix.compile (v2 u v)]
    have ext:∀ f∈Γ,f∈Δ:=fun f hf=>List.mem_append_left _ hf
    have p:=properPrefixEq u v m (hyp (by simp [Δ])) (weaken lu ext)
    exact (under T Δ).or_inl (prefixEqAt m u v k a b p (weaken live ext) (weaken ga ext) (weaken gb ext))
  · apply introImp
    let Δ:=Γ++[firstDifference.compile (v2 u v)]
    have ext:∀ f∈Γ,f∈Δ:=fun f hf=>List.mem_append_left _ hf
    apply withFirstDiff u v m n (.or (.eq a b) (orderedPair a b)) (weaken lu ext) (weaken lv ext) (hyp (by simp [Δ]))
    intro Ψ j c d ex2 jl _ gc gd cmp pref
    have ex3:∀ f∈Γ,f∈Ψ:=fun f hf=>ex2 f (ext f hf)
    exact firstDiffHead u v k j m a b c d (weaken lin ex3) (weaken ok ex3) (weaken lu ex3)
      (weaken common ex3) pref cmp jl (weaken ga ex3) (weaken gb ex3) gc gd

#print axioms commonPrefixHead
end L2Logic.OmegaExponent
