import OrdinalAnalysisAdaptersACA0WOP436.OmegaRunSource

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 500000
namespace L2Logic.OmegaExponent
open L2Logic.L2 L2Logic.ACA0.Context L2Logic.Arithmetized L2Logic.Arithmetized.Relation L2Logic.Arithmetized.Trajectory
open PALogic.Spec.PA PALogic.PRRepresentation Aperture.Bridge
open ParameterFreeReaders.PackedWords
open WordModel
variable {T:L2Logic.L2.Form→Prop}{Γ:List L2.Form}

theorem notLtFromEq {a b:Term}(e:D T Γ (.eq a b)):D T Γ (.neg (.lt a b)) := by
  apply mp ((under T Γ).contrapos ?_) (notLtSelf a)
  apply introImp
  let Δ:=Γ++[L2.Form.lt a b]
  have ex:∀ f∈Γ,f∈Δ:=fun f hf=>List.mem_append_left _ hf
  exact mp (ltRwRight a (eqSymm (weaken e ex))) (hyp (by simp))

theorem notLtReverse {a b:Term}(h:D T Γ (.lt a b)):D T Γ (.neg (.lt b a)) := by
  apply mp ((under T Γ).contrapos ?_) (notLtSelf a)
  apply introImp
  let Δ:=Γ++[L2.Form.lt b a]
  have ex:∀ f∈Γ,f∈Δ:=fun f hf=>List.mem_append_left _ hf
  exact ltTrans (weaken h ex) (hyp (by simp))

theorem ltBelowWeak {a b c:Term}(h:D T Γ (.lt a b))(le:D T Γ (.neg (.lt c b))):
    D T Γ (.lt a c) := by
  have tri:D T Γ (.or (.eq b c) (.or (.lt b c) (.lt c b))):=lift (compareTotal b c)
  apply mp ((under T Γ).or_elim ?_ ?_) tri
  · apply introImp
    let Δ:=Γ++[L2.Form.eq b c]
    have ex:∀ f∈Γ,f∈Δ:=fun f hf=>List.mem_append_left _ hf
    exact mp (ltRwRight a (hyp (by simp))) (weaken h ex)
  · apply (under T Γ).or_elim
    · apply introImp
      let Δ:=Γ++[L2.Form.lt b c]
      have ex:∀ f∈Γ,f∈Δ:=fun f hf=>List.mem_append_left _ hf
      exact ltTrans (weaken h ex) (hyp (by simp))
    · apply introImp
      let Δ:=Γ++[L2.Form.lt c b]
      have ex:∀ f∈Γ,f∈Δ:=fun f hf=>List.mem_append_left _ hf
      exact mp (mp ((under T Δ).ex_falso _ _) (weaken le ex)) (hyp (by simp))

theorem sharedRunPrefix (u v k j m n p q e:Term)
    (pref:D T Γ (prefixEq.compile (v3 k u v)))
    (lu:D T Γ (graph lengthPR (fun _=>u) m))
    (lv:D T Γ (graph lengthPR (fun _=>v) n))
    (ru:D T Γ (graph runEndProgram (v3 u k e) p))
    (rv:D T Γ (graph runEndProgram (v3 v k e) q))
    (jp:D T Γ (.neg (.lt p j)))(jq:D T Γ (.neg (.lt q j))):
    D T Γ (prefixEq.compile (v3 j u v)) := by
  apply prefixEqIntro
  intro Δ i a b ex3 lt ga gb
  have tri:D T Δ (.or (.eq i k) (.or (.lt i k) (.lt k i))):=lift (compareTotal i k)
  have rest (Θ:List L2.Form)(ex4:∀ f∈Δ,f∈Θ)(lo:D T Θ (.neg (.lt i k))):D T Θ (.eq a b):=by
    have ex5:∀ f∈Γ,f∈Θ:=fun f hf=>ex4 f (ex3 f hf)
    have ip:=ltBelowWeak (weaken lt ex4) (weaken jp ex5)
    have iq:=ltBelowWeak (weaken lt ex4) (weaken jq ex5)
    have hu:=runPrefixSource u k e m p i a (weaken lu ex5) (weaken ru ex5) (weaken ga ex4) lo ip
    have hv:=runPrefixSource v k e n q i b (weaken lv ex5) (weaken rv ex5) (weaken gb ex4) lo iq
    exact eqTrans hu.2 (eqSymm hv.2)
  apply mp ((under T Δ).or_elim ?_ ?_) tri
  · apply introImp
    let Θ:=Δ++[L2.Form.eq i k]
    exact rest Θ (fun f hf=>List.mem_append_left _ hf) (notLtFromEq (hyp (by simp [Θ])))
  · apply (under T Δ).or_elim
    · apply introImp
      let Θ:=Δ++[L2.Form.lt i k]
      have ex4:∀ f∈Δ,f∈Θ:=fun f hf=>List.mem_append_left _ hf
      have ex5:∀ f∈Γ,f∈Θ:=fun f hf=>ex4 f (ex3 f hf)
      exact prefixEqAt k u v i a b (weaken pref ex5) (hyp (by simp)) (weaken ga ex4) (weaken gb ex4)
    · apply introImp
      let Θ:=Δ++[L2.Form.lt k i]
      exact rest Θ (fun f hf=>List.mem_append_left _ hf) (notLtReverse (hyp (by simp [Θ])))

theorem runNextSmaller (v k q n e b:Term)
    (ok:D T Γ (validWord.compile (fun _=>v)))
    (lv:D T Γ (graph lengthPR (fun _=>v) n))
    (rv:D T Γ (graph runEndProgram (v3 v k e) q))
    (atHead:D T Γ (graph entryPR (v2 k v) e))
    (atEnd:D T Γ (graph entryPR (v2 q v) b))
    (oldLive:D T Γ (.lt k n))(newLive:D T Γ (.lt q n)):
    D T Γ (orderedPair b e) := by
  have kq:=runPositiveSource v k e n q lv atHead rv oldLive
  have wn:=validNonincrease v k q n e b ok lv atHead atEnd kq newLive
  have ne:=runNextSource v k e n q b lv rv atEnd newLive
  apply mp ((under T Γ).or_elim ?_ ((under T Γ).imp_id _)) wn
  apply introImp
  let Δ:=Γ++[L2.Form.eq b e]
  have ex:∀ f∈Γ,f∈Δ:=fun f hf=>List.mem_append_left _ hf
  exact mp (mp ((under T Δ).ex_falso _ _) (weaken ne ex)) (hyp (by simp))

/-- Literal multiplicity stabilization inequality: among lexicographically
descending words with a fixed common prefix and a common residual head,
the endpoint of its leading run cannot rise. -/
theorem runEndpointMonotone (u v k m n p q e:Term)
    (lin:D T Γ linearF)
    (oku:D T Γ (validWord.compile (fun _=>u)))(okv:D T Γ (validWord.compile (fun _=>v)))
    (lu:D T Γ (graph lengthPR (fun _=>u) m))(lv:D T Γ (graph lengthPR (fun _=>v) n))
    (ru:D T Γ (graph runEndProgram (v3 u k e) p))(rv:D T Γ (graph runEndProgram (v3 v k e) q))
    (hu:D T Γ (graph entryPR (v2 k u) e))(hv:D T Γ (graph entryPR (v2 k v) e))
    (ku:D T Γ (.lt k m))(kv:D T Γ (.lt k n))
    (pref:D T Γ (prefixEq.compile (v3 k u v)))(lex:D T Γ (wordLess.compile (v2 u v))):
    D T Γ (.neg (.lt q p)) := by
  have qv := runPositiveSource v k e n q lv hv rv kv
  have bad:D T Γ (.imp (.lt q p) (.eq (.succ .zero) .zero)):=by
    apply introImp
    let Δ:=Γ++[L2.Form.lt q p]
    have ex:∀ f∈Γ,f∈Δ:=fun f hf=>List.mem_append_left _ hf
    have qp:D T Δ (.lt q p):=hyp (by simp [Δ])
    have pr:=sharedRunPrefix u v k q m n p q e (weaken pref ex) (weaken lu ex) (weaken lv ex)
      (weaken ru ex) (weaken rv ex) (notLtReverse qp) (notLtSelf q)
    have nq:=runBoundSource v k e n q (weaken lv ex) (weaken rv ex) (weaken kv ex)
    let goal:=L2.Form.eq (.succ .zero) .zero
    apply withGraphValue entryPR (v2 q u) goal []
    intro a _ ga
    let Ψ:=Δ++[graph entryPR (v2 q u) (.var a)]
    have ex2:∀ f∈Δ,f∈Ψ:=fun f hf=>List.mem_append_left _ hf
    have ex3:∀ f∈Γ,f∈Ψ:=fun f hf=>ex2 f (ex f hf)
    have h:=runPrefixSource u k e m p q (.var a) (weaken lu ex3) (weaken ru ex3) ga
      (notLtReverse (weaken qv ex3)) (weaken qp ex2)
    have gE:=graphEqOutput entryPR (v2 q u) h.2 ga
    have tri:D T Ψ (.or (.eq q n) (.or (.lt q n) (.lt n q))):=lift (compareTotal q n)
    apply mp ((under T Ψ).or_elim ?_ ?_) tri
    · apply introImp
      let Θ:=Ψ++[L2.Form.eq q n]
      have ex4:∀ f∈Ψ,f∈Θ:=fun f hf=>List.mem_append_left _ hf
      have ex5:∀ f∈Γ,f∈Θ:=fun f hf=>ex4 f (ex3 f hf)
      have eq:D T Θ (.eq q n):=hyp (by simp [Θ])
      have lenV:=graphEqOutput lengthPR (fun _=>v) (eqSymm eq) (weaken lv ex5)
      exact noSmallerAtEnd u v q m goal (weaken lin ex5) (weaken oku ex5) (weaken lu ex5)
        lenV (weaken pr (fun f hf=>ex4 f (ex2 f hf))) (notLtReverse (weaken h.1 ex4)) (weaken lex ex5)
    · apply (under T Ψ).or_elim
      · apply introImp
        let Θ:=Ψ++[L2.Form.lt q n]
        have ex4:∀ f∈Ψ,f∈Θ:=fun f hf=>List.mem_append_left _ hf
        have ex5:∀ f∈Γ,f∈Θ:=fun f hf=>ex4 f (ex3 f hf)
        have live:D T Θ (.lt q n):=hyp (by simp [Θ])
        apply withGraphValue entryPR (v2 q v) goal []
        intro b _ gb
        let Ω:=Θ++[graph entryPR (v2 q v) (.var b)]
        have ex6:∀ f∈Θ,f∈Ω:=fun f hf=>List.mem_append_left _ hf
        have ex7:∀ f∈Ψ,f∈Ω:=fun f hf=>ex6 f (ex4 f hf)
        have ex8:∀ f∈Γ,f∈Ω:=fun f hf=>ex7 f (ex3 f hf)
        have less:=runNextSmaller v k q n e (.var b) (weaken okv ex8) (weaken lv ex8) (weaken rv ex8)
          (weaken hv ex8) gb (weaken kv ex8) (weaken live ex6)
        have weak:=commonPrefixHead u v q m n e (.var b) (weaken lin ex8) (weaken oku ex8)
          (weaken lu ex8) (weaken lv ex8) (weaken pr (fun f hf=>ex7 f (ex2 f hf)))
          (weaken lex ex8) (weaken h.1 ex7) (weaken gE ex7) gb
        have de:=validEntry u k m e (weaken oku ex8) (weaken lu ex8) (weaken hu ex8) (weaken ku ex8)
        have db:=validEntry v q n (.var b) (weaken okv ex8) (weaken lv ex8) gb (weaken live ex6)
        have no:=linearIrrefl e (weaken lin ex8) de
        apply mp ((under T Ω).or_elim ?_ ?_) weak
        · apply introImp
          let Φ:=Ω++[L2.Form.eq e (.var b)]
          have ex9:∀ f∈Ω,f∈Φ:=fun f hf=>List.mem_append_left _ hf
          have eq:D T Φ (.eq e (.var b)):=hyp (by simp [Φ])
          have self:=orderAtEq (weaken less ex9) (eqSymm eq) (eqRefl _)
          exact mp (mp ((under T Φ).ex_falso _ goal) (weaken no ex9)) self
        · apply introImp
          let Φ:=Ω++[orderedPair e (.var b)]
          have ex9:∀ f∈Ω,f∈Φ:=fun f hf=>List.mem_append_left _ hf
          have edge:D T Φ (orderedPair e (.var b)):=hyp (by simp [Φ])
          have self:=linearTrans e (.var b) e (weaken (weaken lin ex8) ex9)
            (weaken de ex9) (weaken db ex9) (weaken de ex9) edge (weaken less ex9)
          exact mp (mp ((under T Φ).ex_falso _ goal) (weaken no ex9)) self
      · apply introImp
        let Θ:=Ψ++[L2.Form.lt n q]
        have ex4:∀ f∈Ψ,f∈Θ:=fun f hf=>List.mem_append_left _ hf
        exact mp (mp ((under T Θ).ex_falso _ goal) (weaken nq (fun f hf=>ex4 f (ex2 f hf)))) (hyp (by simp))
  exact mp ((under T Γ).contrapos bad) (lift (.ax (.pa1 .zero)))

#print axioms sharedRunPrefix
#print axioms runNextSmaller
#print axioms runEndpointMonotone
end L2Logic.OmegaExponent
