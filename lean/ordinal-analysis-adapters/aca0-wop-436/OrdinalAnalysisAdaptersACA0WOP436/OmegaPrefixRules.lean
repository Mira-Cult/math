import OrdinalAnalysisAdaptersACA0WOP436.OmegaHeadMonotone

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 500000
namespace L2Logic.OmegaExponent
open L2Logic.L2 L2Logic.ACA0.Context L2Logic.Arithmetized L2Logic.Arithmetized.Relation L2Logic.Arithmetized.Trajectory
open PALogic.Spec.PA PALogic.PRRepresentation Aperture.Bridge
open ParameterFreeReaders.PackedWords
variable {T:L2Logic.L2.Form→Prop}{Γ:List L2.Form}

theorem prefixRefl (k u:Term):D T Γ (prefixEq.compile (v3 k u u)) := by
  apply prefixEqIntro
  intro Δ i a b _ _ ga gb
  exact compileFunctional entryPR Δ (v2 i u) a b ga gb

theorem prefixSymm (k u v:Term)(h:D T Γ (prefixEq.compile (v3 k u v))):
    D T Γ (prefixEq.compile (v3 k v u)) := by
  apply prefixEqIntro
  intro Δ i a b ex lt ga gb
  exact eqSymm (prefixEqAt k u v i b a (weaken h ex) lt gb ga)

theorem prefixTrans (k u v w:Term)(h:D T Γ (prefixEq.compile (v3 k u v)))
    (g:D T Γ (prefixEq.compile (v3 k v w))):
    D T Γ (prefixEq.compile (v3 k u w)) := by
  apply prefixEqIntro
  intro Δ i a c ex lt ga gc
  apply withGraphValue entryPR (v2 i v) (.eq a c) []
  intro b _ gb
  let Θ:=Δ++[graph entryPR (v2 i v) (.var b)]
  have ex2:∀ f∈Δ,f∈Θ:=fun f hf=>List.mem_append_left _ hf
  have ex3:∀ f∈Γ,f∈Θ:=fun f hf=>ex2 f (ex f hf)
  exact eqTrans (prefixEqAt k u v i a (.var b) (weaken h ex3) (weaken lt ex2) (weaken ga ex2) gb)
    (prefixEqAt k v w i (.var b) c (weaken g ex3) (weaken lt ex2) gb (weaken gc ex2))

theorem prefixRestrictLt (k l u v:Term)(h:D T Γ (prefixEq.compile (v3 l u v)))
    (kl:D T Γ (.lt k l)):
    D T Γ (prefixEq.compile (v3 k u v)) := by
  apply prefixEqIntro
  intro Δ i a b ex lt ga gb
  exact prefixEqAt l u v i a b (weaken h ex) (ltTrans lt (weaken kl ex)) ga gb

/-- A word ending at the common prefix cannot have a strict predecessor
with that same prefix and length at least the prefix length. The original
lexicographic order and set-coded exponent relation appear in the statement. -/
theorem noSmallerAtEnd (u v k m:Term)(goal:L2.Form)
    (lin:D T Γ linearF)(ok:D T Γ (validWord.compile (fun _=>u)))
    (lu:D T Γ (graph lengthPR (fun _=>u) m))
    (lv:D T Γ (graph lengthPR (fun _=>v) k))
    (common:D T Γ (prefixEq.compile (v3 k u v)))
    (notShorter:D T Γ (.neg (.lt m k)))
    (lex:D T Γ (wordLess.compile (v2 u v))):
    D T Γ goal := by
  change D T Γ (.or (properPrefix.compile (v2 u v)) (firstDifference.compile (v2 u v))) at lex
  apply mp ((under T Γ).or_elim ?_ ?_) lex
  · apply introImp
    let Δ:=Γ++[properPrefix.compile (v2 u v)]
    have ext:∀ f∈Γ,f∈Δ:=fun f hf=>List.mem_append_left _ hf
    have lt:=properPrefixLength u v m k (hyp (by simp [Δ])) (weaken lu ext) (weaken lv ext)
    exact mp (mp ((under T Δ).ex_falso _ goal) (weaken notShorter ext)) lt
  · apply introImp
    let Δ:=Γ++[firstDifference.compile (v2 u v)]
    have ext:∀ f∈Γ,f∈Δ:=fun f hf=>List.mem_append_left _ hf
    apply withFirstDiff u v m k goal (weaken lu ext) (weaken lv ext) (hyp (by simp [Δ]))
    intro Ψ j a b ex2 jm jk ga gb cmp _
    have ex3:∀ f∈Γ,f∈Ψ:=fun f hf=>ex2 f (ext f hf)
    have eq:=prefixEqAt k u v j a b (weaken common ex3) jk ga gb
    have mem:=validEntry u j m a (weaken ok ex3) (weaken lu ex3) ga jm
    have no:=linearIrrefl a (weaken lin ex3) mem
    exact mp (mp ((under T Ψ).ex_falso _ goal) no) (orderAtEq cmp (eqRefl a) (eqSymm eq))

#print axioms prefixRefl
#print axioms prefixTrans
#print axioms prefixRestrictLt
#print axioms noSmallerAtEnd
end L2Logic.OmegaExponent
