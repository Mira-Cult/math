import OrdinalAnalysisAdaptersACA0WOP436.OmegaClassRefine

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 500000
namespace L2Logic.OmegaExponent
open L2Logic.L2 L2Logic.ACA0.Context L2Logic.Arithmetized L2Logic.Arithmetized.Relation L2Logic.Arithmetized.Trajectory
open PALogic.Spec.PA PALogic.PRRepresentation Aperture.Bridge
open ParameterFreeReaders.PackedWords
variable {T:L2Logic.L2.Form→Prop}{Γ:List L2.Form}

theorem classOwnHead (A:Nat)(w p k e f n:Term)
    (mem:D T Γ ((boundedClass A).compile (v4 w p k e)))
    (lw:D T Γ (graph lengthPR (fun _=>w) n))
    (hf:D T Γ (graph entryPR (v2 k w) f)):
    D T Γ ((boundedClass A).compile (v4 w p k f)) := by
  apply classIntro A w p k f n (classMember A w p k e mem) (classValidWord A w p k e mem)
    (classPrefixEq A w p k e mem) lw (classLength A w p k e n mem lw)
  intro Δ a ext _ ga
  exact (under T Δ).or_inl (compileFunctional entryPR Δ (v2 k w) a f ga (weaken hf ext))

theorem classDescIntro (A:Nat)(v w p k e:Term)
    (cv:D T Γ ((boundedClass A).compile (v4 v p k e)))
    (lex:D T Γ (wordLess.compile (v2 v w))):
    D T Γ ((Relation.ex (classDescBody A)).compile (v4 w p k e)) := by
  apply existsCompileIntro (classDescBody A) (v4 w p k e) v
  have eq:(Fin.cases v (v4 w p k e):Fin 5→Term)=v5 v w p k e:=by
    funext j;exact Fin.cases rfl (fun l=>Fin.cases rfl (fun q=>Fin.cases rfl (fun z=>Fin.cases rfl (fun u=>Fin.cases rfl (fun t=>Fin.elim0 t) u) z) q) l) j
  rw [eq]
  have p1:=projectRead (T:=T) (Γ:=Γ) (boundedClass A) (v4 (0:Fin 5) 2 3 4) (v5 v w p k e)
  have e1:(fun j=>v5 v w p k e (v4 (0:Fin 5) 2 3 4 j))=v4 v p k e:=by
    funext j;exact Fin.cases rfl (fun l=>Fin.cases rfl (fun q=>Fin.cases rfl (fun z=>Fin.cases rfl (fun u=>Fin.elim0 u) z) q) l) j
  rw [e1] at p1
  have p2:=projectRead (T:=T) (Γ:=Γ) wordLess (v2 (0:Fin 5) 1) (v5 v w p k e)
  rw [mapV2] at p2
  exact (under T Γ).and_intro (p1.mpr cv) (p2.mpr lex)

theorem classBadIntro (A:Nat)(w p k e:Term)
    (cw:D T Γ ((boundedClass A).compile (v4 w p k e)))
    (desc:∀ (Δ:List L2.Form)(v:Term),(∀ f∈Γ,f∈Δ)→D T Δ ((boundedClass A).compile (v4 v p k e))→
      D T Δ ((Relation.ex (classDescBody A)).compile (v4 v p k e))):
    D T Γ ((badClass A).compile (v3 p k e)) := by
  apply (under T Γ).and_intro
  · exact existsCompileIntro (boundedClass A) (v3 p k e) w cw
  · apply allCompileIntroFresh (.imp (boundedClass A) (.ex (classDescBody A))) (v3 p k e) []
    intro v _ _ _
    have eq:(Fin.cases (.var v) (v3 p k e):Fin 4→Term)=v4 (.var v) p k e:=by
      funext j;exact Fin.cases rfl (fun l=>Fin.cases rfl (fun q=>Fin.cases rfl (fun z=>Fin.cases rfl (fun t=>Fin.elim0 t) z) q) l) j
    rw [eq]
    apply introImp
    let Δ:=Γ++[(boundedClass A).compile (v4 (.var v) p k e)]
    exact desc Δ (.var v) (fun f hf=>List.mem_append_left _ hf) (hyp (by simp [Δ]))

theorem badClassLower (A:Nat)(w p k e f n:Term)
    (lin:D T Γ linearF)(df:D T Γ (.mem f 1))(de:D T Γ (.mem e 1))(fe:D T Γ (orderedPair f e))
    (bad:D T Γ ((badClass A).compile (v3 p k e)))
    (mem:D T Γ ((boundedClass A).compile (v4 w p k e)))
    (lw:D T Γ (graph lengthPR (fun _=>w) n))
    (hf:D T Γ (graph entryPR (v2 k w) f)):
    D T Γ ((badClass A).compile (v3 p k f)) := by
  apply classBadIntro A w p k f (classOwnHead A w p k e f n mem lw hf)
  intro Δ v ext cv
  let goal:=(Relation.ex (classDescBody A)).compile (v4 v p k f)
  apply withGraphValue lengthPR (fun _=>v) goal []
  intro m _ lv
  let Θ:=Δ++[graph lengthPR (fun _=>v) (.var m)]
  have ex2:∀ g∈Δ,g∈Θ:=fun g hg=>List.mem_append_left _ hg
  have ex3:∀ g∈Γ,g∈Θ:=fun g hg=>ex2 g (ext g hg)
  have broad:=broadenClass A v p k f e (.var m) (weaken lin ex3)
    (weaken df ex3) (weaken de ex3) (weaken fe ex3) (weaken cv ex2) lv
  apply withBadSmaller A v p k e goal (weaken bad ex3) broad
  intro Ψ u ex4 cu lex
  have ex5:∀ g∈Γ,g∈Ψ:=fun g hg=>ex4 g (ex3 g hg)
  apply withGraphValue lengthPR (fun _=>u) goal []
  intro l _ lu
  let Ω:=Ψ++[graph lengthPR (fun _=>u) (.var l)]
  have ex6:∀ g∈Ψ,g∈Ω:=fun g hg=>List.mem_append_left _ hg
  have ex7:∀ g∈Θ,g∈Ω:=fun g hg=>ex6 g (ex4 g hg)
  have ex8:∀ g∈Γ,g∈Ω:=fun g hg=>ex6 g (ex5 g hg)
  have narrowed:=narrowClassOfSmaller A u v p k e f (.var l) (.var m) (weaken lin ex8)
    (weaken df ex8) (weaken bad ex8) (weaken cu ex6) (weaken broad ex7)
    (weaken cv (fun g hg=>ex7 g (ex2 g hg))) lu (weaken lv ex7) (weaken lex ex6)
  exact classDescIntro A u v p k f narrowed (weaken lex ex6)

theorem badBoundIntro (A:Nat)(p k e:Term)
    (de:D T Γ (.mem e 1))
    (bad:D T Γ ((badClass A).compile (v3 p k e))):
    D T Γ ((badBound A).compile (fun _=>e)) := by
  apply (under T Γ).and_intro ((memCompileValue (.proj 0) (fun _=>e) 1 e (eqRefl _)).mpr de)
  apply existsCompileIntro (.ex (badClass A)) (fun _=>e) k
  have e1:(Fin.cases k (fun _=>e):Fin 2→Term)=v2 k e:=by
    funext j;exact Fin.cases rfl (fun q=>Fin.cases rfl (fun z=>Fin.elim0 z) q) j
  rw [e1]
  exact existsCompileIntro (badClass A) (v2 k e) p bad

theorem badBoundDomain (A:Nat)(e:Term)(h:D T Γ ((badBound A).compile (fun _=>e))):
    D T Γ (.mem e 1) :=
  (memCompileValue (.proj 0) (fun _=>e) 1 e (eqRefl _)).mp (mp ((under T Γ).and_left _ _) h)

theorem withBoundBadClass (A:Nat)(e:Term)(goal:L2.Form)
    (h:D T Γ ((badBound A).compile (fun _=>e)))
    (branch:∀ (Δ:List L2.Form)(p k:Term),(∀ f∈Γ,f∈Δ)→
      D T Δ ((badClass A).compile (v3 p k e))→D T Δ goal):D T Γ goal := by
  have ex:D T Γ ((Relation.ex (.ex (badClass A))).compile (fun _=>e)):=mp ((under T Γ).and_right _ _) h
  apply existsCompileElimFresh (.ex (badClass A)) (fun _=>e) goal ex []
  intro k _ _ _ _
  have ek:(Fin.cases (.var k) (fun _=>e):Fin 2→Term)=v2 (.var k) e:=by
    funext j;exact Fin.cases rfl (fun q=>Fin.cases rfl (fun z=>Fin.elim0 z) q) j
  rw [ek]
  let Δ:=Γ++[(Relation.ex (badClass A)).compile (v2 (.var k) e)]
  have ext:∀ f∈Γ,f∈Δ:=fun f hf=>List.mem_append_left _ hf
  have ex2:D T Δ ((Relation.ex (badClass A)).compile (v2 (.var k) e)):=hyp (by simp [Δ])
  apply existsCompileElimFresh (badClass A) (v2 (.var k) e) goal ex2 []
  intro p _ _ _ _
  have ep:(Fin.cases (.var p) (v2 (.var k) e):Fin 3→Term)=v3 (.var p) (.var k) e:=by
    funext j;exact Fin.cases rfl (fun q=>Fin.cases rfl (fun z=>Fin.cases rfl (fun u=>Fin.elim0 u) z) q) j
  rw [ep]
  let Ψ:=Δ++[(badClass A).compile (v3 (.var p) (.var k) e)]
  have ex3:∀ f∈Γ,f∈Ψ:=fun f hf=>List.mem_append_left _ (ext f hf)
  exact branch Ψ (.var p) (.var k) ex3 (hyp (by simp [Ψ]))

#print axioms badClassLower
#print axioms badBoundIntro
#print axioms withBoundBadClass
end L2Logic.OmegaExponent
