import OrdinalAnalysisAdaptersACA0WOP436.OmegaMinimalContradiction

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 500000
namespace L2Logic.OmegaExponent
open L2Logic.L2 L2Logic.ACA0.Context L2Logic.Arithmetized L2Logic.Arithmetized.Relation L2Logic.Arithmetized.Trajectory
open PALogic.Spec.PA PALogic.PRRepresentation Aperture.Bridge
open ParameterFreeReaders.PackedWords WordModel
variable {T:L2Logic.L2.Form→Prop}{Γ:List L2.Form}

def rangeMember (A:Nat):Relation 1 := .and (.mem A (.proj 0)) validWord
def rangeDescBody (A:Nat):Relation 2 := .and ((rangeMember A).project (fun _=>0)) wordLess
def rangeNoLeast (A:Nat):Relation 0 :=
  .all (.imp (rangeMember A) (.ex (rangeDescBody A)))
def badRange (A:Nat):Relation 0 :=
  .and (.ex (rangeMember A)) (rangeNoLeast A)

theorem rangeIntro (A:Nat)(w:Term)(mem:D T Γ (.mem w A))(val:D T Γ (validWord.compile (fun _=>w))):
    D T Γ ((rangeMember A).compile (fun _=>w)) :=
  (under T Γ).and_intro ((memCompileValue (.proj 0) (fun _=>w) A w (eqRefl _)).mpr mem) val
theorem rangeMem (A:Nat)(w:Term)(h:D T Γ ((rangeMember A).compile (fun _=>w))):
    D T Γ (.mem w A) :=
  (memCompileValue (.proj 0) (fun _=>w) A w (eqRefl _)).mp (mp ((under T Γ).and_left _ _) h)
theorem rangeValid (A:Nat)(w:Term)(h:D T Γ ((rangeMember A).compile (fun _=>w))):
    D T Γ (validWord.compile (fun _=>w)) :=mp ((under T Γ).and_right _ _) h

theorem withRangeSmaller (A:Nat)(w:Term)(goal:L2.Form)
    (bad:D T Γ ((badRange A).compile Fin.elim0))
    (mem:D T Γ ((rangeMember A).compile (fun _=>w)))
    (branch:∀ (Δ:List L2.Form)(v:Term),(∀ f∈Γ,f∈Δ)→
      D T Δ ((rangeMember A).compile (fun _=>v))→D T Δ (wordLess.compile (v2 v w))→D T Δ goal):
    D T Γ goal := by
  have all:D T Γ ((rangeNoLeast A).compile Fin.elim0):=mp ((under T Γ).and_right _ _) bad
  have h:=allCompileElim (.imp (rangeMember A) (.ex (rangeDescBody A))) Fin.elim0 w all
  have ew:(Fin.cases w Fin.elim0:Fin 1→Term)=(fun _=>w):=by
    funext i;exact Fin.cases rfl (fun z=>Fin.elim0 z) i
  rw [ew] at h
  have ex:=mp h mem
  apply existsCompileElimFresh (rangeDescBody A) (fun _=>w) goal ex []
  intro v _ _ _ _
  have ev:(Fin.cases (.var v) (fun _=>w):Fin 2→Term)=v2 (.var v) w:=by
    funext i;exact Fin.cases rfl (fun k=>Fin.cases rfl (fun z=>Fin.elim0 z) k) i
  rw [ev]
  let Δ:=Γ++[(rangeDescBody A).compile (v2 (.var v) w)]
  have h':D T Δ ((rangeDescBody A).compile (v2 (.var v) w)):=hyp (by simp [Δ])
  exact branch Δ (.var v) (fun f hf=>List.mem_append_left _ hf)
    ((projectRead (rangeMember A) (fun _=>0) (v2 (.var v) w)).mp (mp ((under T Δ).and_left _ _) h'))
    (mp ((under T Δ).and_right _ _) h')

theorem prefixZero (u v:Term):D T Γ (prefixEq.compile (v3 .zero u v)) := by
  apply prefixEqIntro
  intro Δ i a b _ lt _ _
  exact mp (mp ((under T Δ).ex_falso _ _) (lift (.ax (.ltZero i)))) lt

theorem rangeLive (A:Nat)(w n:Term)(lin:D T Γ linearF)
    (bad:D T Γ ((badRange A).compile Fin.elim0))
    (mem:D T Γ ((rangeMember A).compile (fun _=>w)))
    (lw:D T Γ (graph lengthPR (fun _=>w) n)):
    D T Γ (.lt .zero n) := by
  apply ltOfNotReverseAndNe .zero n (lift (.ax (.ltZero n)))
  have eqBad:D T Γ (.imp (.eq .zero n) (.eq (.succ .zero) .zero)):=by
    apply introImp
    let Δ:=Γ++[L2.Form.eq .zero n]
    have ext:∀ g∈Γ,g∈Δ:=fun g hg=>List.mem_append_left _ hg
    have eq:D T Δ (.eq .zero n):=hyp (by simp [Δ])
    have lw0:=graphEqOutput lengthPR (fun _=>w) (eqSymm eq) (weaken lw ext)
    let goal:=L2.Form.eq (.succ .zero) .zero
    apply withRangeSmaller A w goal (weaken bad ext) (weaken mem ext)
    intro Θ v ex2 cv lex
    have ex3:∀ g∈Γ,g∈Θ:=fun g hg=>ex2 g (ext g hg)
    apply withGraphValue lengthPR (fun _=>v) goal []
    intro m _ lv
    let Ψ:=Θ++[graph lengthPR (fun _=>v) (.var m)]
    have ex4:∀ g∈Θ,g∈Ψ:=fun g hg=>List.mem_append_left _ hg
    have ex5:∀ g∈Γ,g∈Ψ:=fun g hg=>ex4 g (ex3 g hg)
    exact noSmallerAtEnd v w .zero (.var m) goal (weaken lin ex5)
      (rangeValid A v (weaken cv ex4)) lv (weaken lw0 (fun g hg=>ex4 g (ex2 g hg)))
      (prefixZero v w) (lift (.ax (.ltZero _))) (weaken lex ex4)
  exact mp ((under T Γ).contrapos eqBad) (lift (.ax (.pa1 .zero)))

theorem initialBadClass (A:Nat)(w n e:Term)(lin:D T Γ linearF)
    (bad:D T Γ ((badRange A).compile Fin.elim0))
    (mem:D T Γ ((rangeMember A).compile (fun _=>w)))
    (lw:D T Γ (graph lengthPR (fun _=>w) n))
    (head:D T Γ (graph entryPR (v2 .zero w) e)):
    D T Γ ((badClass A).compile (v3 w .zero e)) := by
  have live:=rangeLive A w n lin bad mem lw
  have de:=validEntry w .zero n e (rangeValid A w mem) lw head live
  have self:D T Γ ((boundedClass A).compile (v4 w w .zero e)):=by
    apply classIntro A w w .zero e n (rangeMem A w mem) (rangeValid A w mem)
      (prefixZero w w) lw (lift (.ax (.ltZero n)))
    intro Δ a ext _ ga
    exact (under T Δ).or_inl (compileFunctional entryPR Δ (v2 .zero w) a e ga (weaken head ext))
  apply classBadIntro A w w .zero e self
  intro Δ v ext cv
  let goal:=(Relation.ex (classDescBody A)).compile (v4 v w .zero e)
  have rv:=rangeIntro A v (classMember A v w .zero e cv) (classValidWord A v w .zero e cv)
  apply withRangeSmaller A v goal (weaken bad ext) rv
  intro Ψ u ex2 cu lex
  apply withGraphValue lengthPR (fun _=>v) goal []
  intro m _ lv
  let Θ:=Ψ++[graph lengthPR (fun _=>v) (.var m)]
  have ex3:∀ g∈Ψ,g∈Θ:=fun g hg=>List.mem_append_left _ hg
  apply withGraphValue lengthPR (fun _=>u) goal []
  intro l _ lu
  let Ω:=Θ++[graph lengthPR (fun _=>u) (.var l)]
  have ex4:∀ g∈Θ,g∈Ω:=fun g hg=>List.mem_append_left _ hg
  have ex5:∀ g∈Ψ,g∈Ω:=fun g hg=>ex4 g (ex3 g hg)
  have ex6:∀ g∈Δ,g∈Ω:=fun g hg=>ex5 g (ex2 g hg)
  have ex7:∀ g∈Γ,g∈Ω:=fun g hg=>ex6 g (ext g hg)
  have cv':=weaken cv ex6
  have cu':=weaken cu ex5
  have lv':=weaken lv ex4
  have lin':=weaken lin ex7
  have bad':=weaken bad ex7
  have ulive:=rangeLive A u (.var l) lin' bad' cu' lu
  have vlive:=rangeLive A v (.var m) lin' bad' (weaken rv ex6) lv'
  have newClass:D T Ω ((boundedClass A).compile (v4 u w .zero e)):=by
    apply classIntro A u w .zero e (.var l) (rangeMem A u cu') (rangeValid A u cu')
      (prefixZero u w) lu (lift (.ax (.ltZero _)))
    intro Φ a ex8 _ ga
    let goal':=L2.Form.or (.eq a e) (orderedPair a e)
    apply withGraphValue entryPR (v2 .zero v) goal' []
    intro b _ gb
    let Χ:=Φ++[graph entryPR (v2 .zero v) (.var b)]
    have ex9:∀ g∈Φ,g∈Χ:=fun g hg=>List.mem_append_left _ hg
    have ex10:∀ g∈Ω,g∈Χ:=fun g hg=>ex9 g (ex8 g hg)
    have ab:=commonPrefixHead u v .zero (.var l) (.var m) a (.var b) (weaken lin' ex10)
      (rangeValid A u (weaken cu' ex10)) (weaken lu ex10) (weaken lv' ex10)
      (prefixZero u v) (weaken (weaken lex ex5) ex10) (weaken ulive ex10) (weaken ga ex9) gb
    have be:=classHeadBound A v w .zero e (.var m) (.var b) (weaken cv' ex10) (weaken lv' ex10) gb (weaken vlive ex10)
    have da:=validEntry u .zero (.var l) a (rangeValid A u (weaken cu' ex10)) (weaken lu ex10) (weaken ga ex9) (weaken ulive ex10)
    have db:=validEntry v .zero (.var m) (.var b) (classValidWord A v w .zero e (weaken cv' ex10))
      (weaken lv' ex10) gb (weaken vlive ex10)
    exact weakTrans a (.var b) e (weaken lin' ex10) da db (weaken de (fun g hg=>ex10 g (ex7 g hg))) ab be
  exact classDescIntro A u v w .zero e newClass (weaken lex ex5)

theorem initialBadBound (A:Nat)(lin:D T Γ linearF)(bad:D T Γ ((badRange A).compile Fin.elim0)):
    D T Γ ((Relation.ex (badBound A)).compile Fin.elim0) := by
  let goal:=(Relation.ex (badBound A)).compile Fin.elim0
  have nonempty:D T Γ ((Relation.ex (rangeMember A)).compile Fin.elim0):=mp ((under T Γ).and_left _ _) bad
  apply existsCompileElimFresh (rangeMember A) Fin.elim0 goal nonempty []
  intro w _ _ _ _
  have eq:(Fin.cases (.var w) Fin.elim0:Fin 1→Term)=(fun _=>.var w):=by funext j;exact Fin.cases rfl (fun z=>Fin.elim0 z) j
  rw [eq]
  let Δ:=Γ++[(rangeMember A).compile (fun _=>.var w)]
  have ext:∀ f∈Γ,f∈Δ:=fun f hf=>List.mem_append_left _ hf
  have mem:D T Δ ((rangeMember A).compile (fun _=>.var w)):=hyp (by simp [Δ])
  apply withGraphValue lengthPR (fun _=>.var w) goal []
  intro n _ lw
  let Θ:=Δ++[graph lengthPR (fun _=>.var w) (.var n)]
  have ex2:∀ f∈Δ,f∈Θ:=fun f hf=>List.mem_append_left _ hf
  apply withGraphValue entryPR (v2 .zero (.var w)) goal []
  intro e _ head
  let Ψ:=Θ++[graph entryPR (v2 .zero (.var w)) (.var e)]
  have ex3:∀ f∈Θ,f∈Ψ:=fun f hf=>List.mem_append_left _ hf
  have ex4:∀ f∈Δ,f∈Ψ:=fun f hf=>ex3 f (ex2 f hf)
  have ex5:∀ f∈Γ,f∈Ψ:=fun f hf=>ex4 f (ext f hf)
  have lin':=weaken lin ex5
  have bad':=weaken bad ex5
  have mem':=weaken mem ex4
  have lw':=weaken lw ex3
  have live:=rangeLive A (.var w) (.var n) lin' bad' mem' lw'
  have de:=validEntry (.var w) .zero (.var n) (.var e) (rangeValid A (.var w) mem') lw' head live
  have cls:=initialBadClass A (.var w) (.var n) (.var e) lin' bad' mem' lw' head
  apply existsCompileIntro (badBound A) Fin.elim0 (.var e)
  have ef:(Fin.cases (.var e) Fin.elim0:Fin 1→Term)=(fun _=>.var e):=by funext j;exact Fin.cases rfl (fun z=>Fin.elim0 z) j
  rw [ef]
  exact badBoundIntro A (.var w) .zero (.var e) de cls

#print axioms rangeLive
#print axioms initialBadClass
#print axioms initialBadBound
end L2Logic.OmegaExponent
