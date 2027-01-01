import OrdinalAnalysisAdaptersClosedOpeningReader436.BoardBuildSeal
import OrdinalAnalysisAdaptersClosedOpeningReader436.BoardBuildReplay
set_option autoImplicit false
namespace Aperture.Graded.Port.DirectReader
open Aperture.Graded ParameterFreeReaders ReturnTree Checked

theorem childBindCases {q r : Plan} (h : q.childBind=some r) :
    (∃ a b,q.goal=.arr a b ∧ r=q.lambda a b) ∨
    (∃ b,q.goal=.closed b ∧ r=q.enter b) ∨
    (∃ b,q.goal=.fold b ∧ r=q.store b) := by
  cases e : q.goal <;> simp [Plan.childBind,e] at h
  · exact .inl ⟨_,_,rfl,h.symm⟩
  · exact .inr (.inl ⟨_,rfl,h.symm⟩)
  · exact .inr (.inr ⟨_,rfl,h.symm⟩)

theorem compileDigitSound {m d : Nat} {op : ParameterFreeReaders.Op} {q : Plan}
    (h : q.valid m d) (rec : Builder m d) (n : Nat) (sound : BuilderSound op rec n)
    (hf : q.fuel<n+1) (Q : SlotBank) (stable : ∀ i,Stable (Q i))
    (xs : List Cell) (e : List Value) (hp : EnvPool m d op q Q xs e) (x : Cell) (a : Nat) :
    LocalSim m d op (Related m d op q.goal q.depth Q)
      (step (board m d) x [] a (.build q xs)) (.eval (compileDigitDir h rec a).term e .done) := by
  obtain ⟨vs,defs,he,hp',hdefs⟩:=hp
  have hn : xs.length=q.pool.length := hp'.lengths.1
  have hp : EnvPool m d op q Q xs e := ⟨vs,defs,he,hp',hdefs⟩
  have stepEq : step (board m d) x [] a (.build q xs)=
      match (q.build m d q.pool.length a).getD (.pick xs.length) with
      | .pick i=>pick xs i []
      | .bind p=>.run (wrap d (.clos p xs)) []
      | .feed p r=>.run x [.build p xs,.second r xs]
      | .seal p w=>.run x [.build p xs,.unseal,.wire w 0 false]
      | .replay p=>.run x [.build p xs,.unseal,.transport d (gap 1) true] := by
     simp [step,board,hn]
     cases (q.build m d q.pool.length a).getD (.pick q.pool.length) <;> rfl
  rw [stepEq]
  cases hbuild : q.build m d q.pool.length a with
  | none =>
    simp [Option.getD,pick]
    exact localBlocked
  | some move =>
    have facts := buildFacts hbuild
    unfold compileDigitDir
    rw [hbuild]
    cases move with
    | pick i =>
      dsimp only [Option.getD]
      have hread := canonicalPoolQuiet h op vs defs hp'.lengths.2
      rw [←he] at hread
      obtain ⟨y,w,t,hy,ht,hq,hr⟩:=poolPickSound hp' hread i q.goal facts
      rw [ht]
      change LocalSim m d op _ (pick xs i []) (.eval t.term e .done)
      rw [pick,hy]
      exact LocalSim.quiet hq (localReturn hr)
    | bind r =>
      dsimp only [Option.getD]
      obtain ⟨hpos,hchild,hvalid⟩:=facts
      rcases childBindCases hchild with ⟨a,b,hg,rfl⟩|⟨b,hg,rfl⟩|⟨b,hg,rfl⟩
      · exact bindArrowChild h rec n sound hf hg hvalid hpos Q stable xs e hp
      · exact bindClosedChild h rec n sound hf hg hvalid hpos Q stable xs e hp
      · exact bindFoldChild h rec n sound hf hg hvalid hpos Q stable xs e hp
    | feed r s =>
      dsimp only [Option.getD]
      obtain ⟨hpos,hr,hs,hvr,hvs⟩:=facts
      generalize eq : s.goal=D at *
      subst r
      subst s
      exact feedChild h rec n sound hf D hvs hvr hpos Q stable xs e hp x
    | «seal» r w =>
      dsimp only [Option.getD]
      obtain ⟨hpos,hr,hvr,b,hbody,hD,hgoal⟩:=facts
      have hw := sealStencilExact hbuild hbody
      let D := (Form.get d (d+1) (Form.get d (d+1) (a/5)).2).1
      generalize eq : r.goal=F at *
      subst r
      cases w with
      | mk height u hu =>
        change u=b.wire at hw
        subst u
        exact sealChild h rec n sound hf F b D hvr hD hgoal hbody hpos Q stable xs e hp x height hu
    | replay r =>
      dsimp only [Option.getD]
      obtain ⟨hpos,hr,hvr,hdepth,hbody⟩:=facts
      generalize eq : r.goal=F at *
      subst r
      exact replayChild h rec n sound hf F hvr hbody hdepth hpos Q stable xs e hp x

/-- The exact finite compiler accounts for every legal Build digit,
including all representatives with identical board transitions.
No syntax enumeration or choice restriction is introduced. -/
theorem compileDirSound (m d : Nat) (op : ParameterFreeReaders.Op) (n : Nat) :
    BuilderSound op (compileDir m d n) n := by
  induction n with
  | zero =>
    intro q h hf
    omega
  | succ n ih =>
    intro q h hf Q stable xs e hp x
    change LocalSim m d op (Related m d op q.goal q.depth Q) (.run x [.build q xs])
      (.eval (chooseMenu ((List.range (Numerical.period d)).map (compileDigitDir h (compileDir m d n))) (fallback h)).term e .done)
    apply localMenu (relatedStable m d op q.goal q.depth Q stable) x [] (.build q xs) _ _ e
      (fun a=>a%Numerical.period d)
    intro a ha
    have hmod : a%Numerical.period d<Numerical.period d := Nat.mod_lt _ (Numerical.period_pos d)
    have hget : (((List.range (Numerical.period d)).map (compileDigitDir h (compileDir m d n)))[a%Numerical.period d]?).getD (fallback h)=
      compileDigitDir h (compileDir m d n) (a%Numerical.period d) := by simp [hmod]
    rw [hget]
    have hper := Numerical.build_mod q h xs.length a
    have heq : step (board m d) x [] a (.build q xs)=
      step (board m d) x [] (a%Numerical.period d) (.build q xs) := by simp [step,board,hper]
    rw [heq]
    exact compileDigitSound h (compileDir m d n) n ih hf Q stable xs e hp x _

#print axioms compileDirSound
end Aperture.Graded.Port.DirectReader
