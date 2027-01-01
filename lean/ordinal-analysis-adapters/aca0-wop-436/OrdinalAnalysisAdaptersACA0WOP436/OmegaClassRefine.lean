import OrdinalAnalysisAdaptersACA0WOP436.OmegaBadClass

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 500000
namespace L2Logic.OmegaExponent
open L2Logic.L2 L2Logic.ACA0.Context L2Logic.Arithmetized L2Logic.Arithmetized.Relation L2Logic.Arithmetized.Trajectory
open PALogic.Spec.PA PALogic.PRRepresentation Aperture.Bridge
open ParameterFreeReaders.PackedWords
variable {T:L2Logic.L2.Form→Prop}{Γ:List L2.Form}

theorem withBadSmaller (A:Nat)(w p k e:Term)(goal:L2.Form)
    (bad:D T Γ ((badClass A).compile (v3 p k e)))
    (mem:D T Γ ((boundedClass A).compile (v4 w p k e)))
    (branch:∀ (Δ:List L2.Form)(v:Term),(∀ f∈Γ,f∈Δ)→
       D T Δ ((boundedClass A).compile (v4 v p k e))→
       D T Δ (wordLess.compile (v2 v w))→D T Δ goal):
    D T Γ goal := by
  have ex:=badClassSmaller A w p k e bad mem
  apply existsCompileElimFresh (classDescBody A) (v4 w p k e) goal ex []
  intro v _ _ _ _
  have eq:(Fin.cases (.var v) (v4 w p k e):Fin 5→Term)=v5 (.var v) w p k e:=by
    funext j;exact Fin.cases rfl (fun l=>Fin.cases rfl (fun q=>Fin.cases rfl (fun z=>Fin.cases rfl (fun u=>Fin.cases rfl (fun t=>Fin.elim0 t) u) z) q) l) j
  rw [eq]
  let Δ:=Γ++[(classDescBody A).compile (v5 (.var v) w p k e)]
  have d:D T Δ ((classDescBody A).compile (v5 (.var v) w p k e)):=hyp (by simp [Δ])
  have p1:=projectRead (T:=T) (Γ:=Δ) (boundedClass A) (v4 (0:Fin 5) 2 3 4) (v5 (.var v) w p k e)
  have e1:(fun j=>v5 (.var v) w p k e (v4 (0:Fin 5) 2 3 4 j))=v4 (.var v) p k e:=by
    funext j;exact Fin.cases rfl (fun l=>Fin.cases rfl (fun q=>Fin.cases rfl (fun z=>Fin.cases rfl (fun u=>Fin.elim0 u) z) q) l) j
  rw [e1] at p1
  have p2:=projectRead (T:=T) (Γ:=Δ) wordLess (v2 (0:Fin 5) 1) (v5 (.var v) w p k e)
  rw [mapV2] at p2
  exact branch Δ (.var v) (fun f hf=>List.mem_append_left _ hf)
    (p1.mp (mp ((under T Δ).and_left _ _) d)) (p2.mp (mp ((under T Δ).and_right _ _) d))

theorem classLive (A:Nat)(w p k e n:Term)
    (lin:D T Γ linearF)
    (bad:D T Γ ((badClass A).compile (v3 p k e)))
    (mem:D T Γ ((boundedClass A).compile (v4 w p k e)))
    (lw:D T Γ (graph lengthPR (fun _=>w) n)):
    D T Γ (.lt k n) := by
  have long:=classLength A w p k e n mem lw
  have tri:D T Γ (.or (.eq k n) (.or (.lt k n) (.lt n k))):=lift (compareTotal k n)
  apply mp ((under T Γ).or_elim ?_ ?_) tri
  · apply introImp
    let Δ:=Γ++[L2.Form.eq k n]
    have ext:∀ f∈Γ,f∈Δ:=fun f hf=>List.mem_append_left _ hf
    have eq:D T Δ (.eq k n):=hyp (by simp [Δ])
    have lenw:=graphEqOutput lengthPR (fun _=>w) (eqSymm eq) (weaken lw ext)
    let goal:=L2.Form.lt k n
    apply withBadSmaller A w p k e goal (weaken bad ext) (weaken mem ext)
    intro Θ v ex2 memv lex
    have ex3:∀ f∈Γ,f∈Θ:=fun f hf=>ex2 f (ext f hf)
    apply withGraphValue lengthPR (fun _=>v) goal []
    intro m _ lv
    let Ψ:=Θ++[graph lengthPR (fun _=>v) (.var m)]
    have ex4:∀ f∈Θ,f∈Ψ:=fun f hf=>List.mem_append_left _ hf
    have ex5:∀ f∈Γ,f∈Ψ:=fun f hf=>ex4 f (ex3 f hf)
    have cv:=weaken memv ex4
    have pref:=prefixTrans k v p w (classPrefixEq A v p k e cv)
      (prefixSymm k w p (classPrefixEq A w p k e (weaken mem ex5)))
    exact noSmallerAtEnd v w k (.var m) goal (weaken lin ex5) (classValidWord A v p k e cv) lv
      (weaken lenw (fun f hf=>ex4 f (ex2 f hf))) pref (classLength A v p k e (.var m) cv lv) (weaken lex ex4)
  · apply (under T Γ).or_elim ((under T Γ).imp_id _) ?_
    exact ((under T Γ).ex_falso _ _ |> fun h=>mp h long)

theorem weakTrans (a b c:Term)(lin:D T Γ linearF)
    (da:D T Γ (.mem a 1))(db:D T Γ (.mem b 1))(dc:D T Γ (.mem c 1))
    (ab:D T Γ (.or (.eq a b) (orderedPair a b)))
    (bc:D T Γ (.or (.eq b c) (orderedPair b c))):D T Γ (.or (.eq a c) (orderedPair a c)) := by
  apply mp ((under T Γ).or_elim ?_ ?_) ab
  · apply introImp
    let Δ:=Γ++[L2.Form.eq a b]
    have ex:∀ f∈Γ,f∈Δ:=fun f hf=>List.mem_append_left _ hf
    have eq:D T Δ (.eq a b):=hyp (by simp [Δ])
    apply mp ((under T Δ).or_elim ?_ ?_) (weaken bc ex)
    · apply introImp
      let Ψ:=Δ++[L2.Form.eq b c]
      have ex2:∀ f∈Δ,f∈Ψ:=fun f hf=>List.mem_append_left _ hf
      exact (under T Ψ).or_inl (eqTrans (weaken eq ex2) (hyp (by simp [Ψ])))
    · apply introImp
      let Ψ:=Δ++[orderedPair b c]
      have ex2:∀ f∈Δ,f∈Ψ:=fun f hf=>List.mem_append_left _ hf
      exact (under T Ψ).or_inr (orderAtEq (hyp (by simp [Ψ])) (eqSymm (weaken eq ex2)) (eqRefl _))
  · apply introImp
    let Δ:=Γ++[orderedPair a b]
    have ex:∀ f∈Γ,f∈Δ:=fun f hf=>List.mem_append_left _ hf
    have ab':D T Δ (orderedPair a b):=hyp (by simp [Δ])
    apply mp ((under T Δ).or_elim ?_ ?_) (weaken bc ex)
    · apply introImp
      let Ψ:=Δ++[L2.Form.eq b c]
      have ex2:∀ f∈Δ,f∈Ψ:=fun f hf=>List.mem_append_left _ hf
      exact (under T Ψ).or_inr (orderAtEq (weaken ab' ex2) (eqRefl _) (hyp (by simp [Ψ])))
    · apply introImp
      let Ψ:=Δ++[orderedPair b c]
      have ex2:∀ f∈Δ,f∈Ψ:=fun f hf=>List.mem_append_left _ hf
      have ex3:∀ f∈Γ,f∈Ψ:=fun f hf=>ex2 f (ex f hf)
      exact (under T Ψ).or_inr (linearTrans a b c (weaken lin ex3) (weaken da ex3) (weaken db ex3) (weaken dc ex3)
        (weaken ab' ex2) (hyp (by simp [Ψ])))

theorem broadenClass (A:Nat)(w p k f e n:Term)
    (lin:D T Γ linearF)
    (df:D T Γ (.mem f 1))(de:D T Γ (.mem e 1))(fe:D T Γ (orderedPair f e))
    (mem:D T Γ ((boundedClass A).compile (v4 w p k f)))
    (lw:D T Γ (graph lengthPR (fun _=>w) n)):
    D T Γ ((boundedClass A).compile (v4 w p k e)) := by
  apply classIntro A w p k e n (classMember A w p k f mem) (classValidWord A w p k f mem)
    (classPrefixEq A w p k f mem) lw (classLength A w p k f n mem lw)
  intro Δ a ex live ga
  have mem':=weaken mem ex
  have weak:=classHeadBound A w p k f n a mem' (weaken lw ex) ga live
  have da:=validEntry w k n a (classValidWord A w p k f mem') (weaken lw ex) ga live
  exact weakTrans a f e (weaken lin ex) da (weaken df ex) (weaken de ex) weak
    ((under T Δ).or_inr (weaken fe ex))

theorem narrowClassOfSmaller (A:Nat)(u v p k e f m n:Term)
    (lin:D T Γ linearF)(df:D T Γ (.mem f 1))
    (bad:D T Γ ((badClass A).compile (v3 p k e)))
    (cu:D T Γ ((boundedClass A).compile (v4 u p k e)))
    (cv:D T Γ ((boundedClass A).compile (v4 v p k e)))
    (nf:D T Γ ((boundedClass A).compile (v4 v p k f)))
    (lu:D T Γ (graph lengthPR (fun _=>u) m))(lv:D T Γ (graph lengthPR (fun _=>v) n))
    (lex:D T Γ (wordLess.compile (v2 u v))):
    D T Γ ((boundedClass A).compile (v4 u p k f)) := by
  apply classIntro A u p k f m (classMember A u p k e cu) (classValidWord A u p k e cu)
    (classPrefixEq A u p k e cu) lu (classLength A u p k e m cu lu)
  intro Δ a ex live ga
  let goal:=L2.Form.or (.eq a f) (orderedPair a f)
  apply withGraphValue entryPR (v2 k v) goal []
  intro b _ gb
  let Ψ:=Δ++[graph entryPR (v2 k v) (.var b)]
  have ex2:∀ f∈Δ,f∈Ψ:=fun f hf=>List.mem_append_left _ hf
  have ex3:∀ f∈Γ,f∈Ψ:=fun f hf=>ex2 f (ex f hf)
  have cu':=weaken cu ex3
  have cv':=weaken cv ex3
  have lu':=weaken lu ex3
  have lv':=weaken lv ex3
  have lin':=weaken lin ex3
  have vlive:=classLive A v p k e n lin' (weaken bad ex3) cv' lv'
  have common:=prefixTrans k u p v (classPrefixEq A u p k e cu')
    (prefixSymm k v p (classPrefixEq A v p k e cv'))
  have ha:=commonPrefixHead u v k m n a (.var b) lin' (classValidWord A u p k e cu')
    lu' lv' common (weaken lex ex3) (weaken live ex2) (weaken ga ex2) gb
  have hb:=classHeadBound A v p k f n (.var b) (weaken nf ex3) lv' gb vlive
  have da:=validEntry u k m a (classValidWord A u p k e cu') lu' (weaken ga ex2) (weaken live ex2)
  have db:=validEntry v k n (.var b) (classValidWord A v p k e cv') lv' gb vlive
  exact weakTrans a (.var b) f lin' da db (weaken df ex3) ha hb

#print axioms classLive
#print axioms weakTrans
#print axioms broadenClass
#print axioms narrowClassOfSmaller
end L2Logic.OmegaExponent
