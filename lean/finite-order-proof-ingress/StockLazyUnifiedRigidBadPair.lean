
import StockLazyUnifiedRigidPairIngress
import SourceProofTransport.Lazy.StockLazyUnifiedFrontBad

set_option warningAsError true

namespace Aperture.Tier.RigidLazyCompiler
open RichGentzen.Signed StockIndexedCutTree
open Aperture.Pure (extend)
open Aperture.Pure.Oracle (Data Job)
open Aperture.Tier.GentzenTypedECompositional.OnlineQuote (Actual Mark)
open StockArithmeticTerminal (bad badRoof badCons)
open StockLazyUnifiedCell (Cell)
open StockLazyUnifiedFront (Code next nextBad revealHead sourceScopes)
open StockLazyUnifiedPlay (playStep Action.badSuccessor newRole)

def choosePairBody (right : Bool) : Pgm :=
  Source.AndIntro.openBoth 0 (.call (if right then 0 else 1) 3)

def forkSeat (right : Bool) (n : Data) (ρ : Env) : Data :=
  .clos (choosePairBody right) (extend n ρ)

/-- One closed lexical strategy, installed before entering the source.
A bad conjunction chooses exactly its right side if bad, otherwise left;
the other's supplier closure is never invoked. The last identity is a
typed ground sink for an atomic bad row, not a claim it may terminate a
well-typed bad proof. Its outside capture is unused. -/
def badSeat (a : Form) (ρ : Env) : Data :=
  match a with
  | .conj l r =>
    if bad r then forkSeat true (badSeat r ρ) ρ else forkSeat false (badSeat l ρ) ρ
  | _ => .clos (.ret 0) ρ

theorem forkSeatIngress (left right n : Data) (ρ φ : Env) (takeRight : Bool) :
    let pair := Data.clos (Source.AndIntro.pairBody 1 0) (extend right (extend left φ))
    Ingress 12 (.invoke (forkSeat takeRight n ρ) pair)
      (.invoke (if takeRight then right else left) n) := by
  dsimp only
  let pair := Data.clos (Source.AndIntro.pairBody 1 0) (extend right (extend left φ))
  let start := extend pair (extend n ρ)
  let cut := (.call (if takeRight then 0 else 1) 3 : Pgm)
  have a := callIngress (choosePairBody takeRight) (extend n ρ) pair
  have b := openIngress start (extend right (extend left φ)) 0 1 0 cut rfl
  have c : Ingress 1 (.run cut (extend right (extend left start)))
      (.invoke (if takeRight then right else left) n) := by
    intro g result mark h
    cases takeRight <;> exact Actual.call h
  exact a.thenDo (b.thenDo c)

theorem exactBadPairIngress {F : Frame} {a b : Form} {src l r : Role}
    (q : Read F src (neg (.conj a b)))
    (L : Body (⟨l,neg a⟩::F)) (R : Body (⟨r,neg b⟩::F))
    (ρ σ : Env) (same : ρ q.slot = badSeat (.conj a b) σ) :
    let u := Data.clos L.1 ρ
    let v := Data.clos (rightBody (a:=a) R).1 (extend u ρ)
    Ingress 19 (.run (andR q L R).1 ρ)
      (.invoke (if bad b then v else u) (if bad b then badSeat b σ else badSeat a σ)) := by
  dsimp only
  have one : Ingress 7 (.run (andR q L R).1 ρ) (.invoke (ρ q.slot) (exactPair L R ρ)) := by
    intro g r marks h
    exact andRActual q L R ρ h
  rw [same] at one
  by_cases e : bad b = true
  · simp only [badSeat,e,ite_true] at one ⊢
    exact one.thenDo (forkSeatIngress _ _ _ _ _ true)
  · simp only [badSeat,e] at one ⊢
    exact one.thenDo (forkSeatIngress _ _ _ _ _ false)


theorem coreNeutralNil {root : StockTheoryLeafEnvelope.Root} {k : Nat}
    {C : Frame} {a : Form} {focus : Role}
    (p : StockLazyUnifiedPlay.PCore (Code root k) k C a)
    (q : Read C focus (neg a)) :
    StockLazyUnifiedPlay.coreToNeutral (sourceScopes root k) p q (.nil a) =
      StockLazyUnifiedPlay.emitPosCore (sourceScopes root k) p q := by
  unfold StockLazyUnifiedPlay.coreToNeutral
  generalize h : (StockReadyAll.reverseZig (.nil a)).toRigid p.rigid = w
  rcases w with ⟨⟨n,walk⟩,bound⟩
  have e : n = 0 := Nat.eq_zero_of_le_zero bound
  subst n
  cases walk
  rfl

theorem actualForkAction {root : StockTheoryLeafEnvelope.Root} {k : Nat}
    {C F : Frame} {a b : Form} {l r focus : Role}
    (read : Read C focus (neg (.conj a b)))
    (L : Code root k (⟨l,neg a⟩::F)) (R : Code root k (⟨r,neg b⟩::F)) (g : CEnv root k C F) :
    playStep (sourceScopes root k) (.pair (.clos L g) (.clos R g)) (.neutral read)
      (.nil (RichGentzen.E.conj a b)) =
      StockLazyUnifiedPlay.emitPosCore (sourceScopes root k) (.pair (.clos L g) (.clos R g)) read := by
  change StockLazyUnifiedPlay.coreToNeutral (sourceScopes root k) (.pair (.clos L g) (.clos R g)) read (.nil _) = _
  exact coreNeutralNil _ _

theorem actualBadRight {root : StockTheoryLeafEnvelope.Root} {k : Nat} (hk : 1 < k)
    {C F : Frame} {a b : Form} {l r focus : Role}
    (read : Read C focus (neg (.conj a b)))
    (L : Code root k (⟨l,neg a⟩::F)) (R : Code root k (⟨r,neg b⟩::F))
    (g : CEnv root k C F) (old : badRoof (bracket C) = true) (choice : bad b = true) :
    let row : Row := ⟨newRole C focus 1,neg b⟩
    let v := Cell.pair (.clos L g) (.clos R g)
    nextBad hk (.play v (.neutral read) (.nil (RichGentzen.E.conj a b))) old =
      .step (row::C) (.play (.clos R (g.lift row)) (.neutral ⟨0,rfl⟩) (.nil b)) (badCons old choice) := by
  dsimp only
  rw [StockLazyUnifiedFront.actual_bad_play,actualForkAction read L R g]
  let row : Row := ⟨newRole C focus 1,neg b⟩
  have eq : (StockLazyUnifiedPlay.emitPosCore (sourceScopes root k)
        (.pair (.clos L g) (.clos R g)) read).badSuccessor old =
      ⟨row::C,⟨.play (.clos R (g.lift row)) (.neutral ⟨0,rfl⟩) (.nil b),badCons old choice⟩⟩ := by
    simp only [StockLazyUnifiedPlay.emitPosCore,StockLazyUnifiedPlay.Action.badSuccessor]
    erw [dite_eq_left choice] <;> rfl
  exact congrArg (fun x => StockLazyUnifiedFront.BadResult.step x.1 x.2.1 x.2.2) eq

theorem actualBadLeft {root : StockTheoryLeafEnvelope.Root} {k : Nat} (hk : 1 < k)
    {C F : Frame} {a b : Form} {l r focus : Role}
    (read : Read C focus (neg (.conj a b)))
    (L : Code root k (⟨l,neg a⟩::F)) (R : Code root k (⟨r,neg b⟩::F))
    (g : CEnv root k C F) (old : badRoof (bracket C) = true) (choice : bad b = false) :
    let row : Row := ⟨newRole C focus 0,neg a⟩
    let v := Cell.pair (.clos L g) (.clos R g)
    ∃ own, nextBad hk (.play v (.neutral read) (.nil (RichGentzen.E.conj a b))) old =
      .step (row::C) (.play (.clos L (g.lift row)) (.neutral ⟨0,rfl⟩) (.nil a)) own := by
  dsimp only
  rw [StockLazyUnifiedFront.actual_bad_play,actualForkAction read L R g]
  have notRight : ¬ bad b = true := by simp [choice]
  let row : Row := ⟨newRole C focus 0,neg a⟩
  have left : bad a = true := by
    have h := StockArithmeticTerminal.badNegative old read.mem
    simpa [bad,choice] using h
  have eq : (StockLazyUnifiedPlay.emitPosCore (sourceScopes root k)
        (.pair (.clos L g) (.clos R g)) read).badSuccessor old =
      ⟨row::C,⟨.play (.clos L (g.lift row)) (.neutral ⟨0,rfl⟩) (.nil a),badCons old left⟩⟩ := by
    simp only [StockLazyUnifiedPlay.emitPosCore,StockLazyUnifiedPlay.Action.badSuccessor]
    erw [dite_eq_right notRight] <;> rfl
  exact ⟨_,congrArg (fun x => StockLazyUnifiedFront.BadResult.step x.1 x.2.1 x.2.2) eq⟩

#print axioms forkSeatIngress
#print axioms exactBadPairIngress
#print axioms actualBadRight
#print axioms actualBadLeft
end Aperture.Tier.RigidLazyCompiler
