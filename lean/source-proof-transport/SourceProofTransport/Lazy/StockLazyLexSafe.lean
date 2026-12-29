import SourceProofTransport.Lazy.StockLazyDualFork

set_option warningAsError true

namespace StockLazyLexSafe
open Z3Source RichGentzen RichGentzen.Signed RichGentzen.Internal StockIndexedCutTree
open StockReadyAll (Value Env SourceTree Cmd Action)

def denial {k : Nat} {C : Frame} {s : Signed} : Value k C s → Bool
  | .deny _ => true
  | .castP _ x => denial x
  | _ => false

def Safe {k : Nat} {C F : Frame} : Env k C F → Prop
  | .nil => True
  | .cons v g => denial v = false ∧ Safe g

theorem readSafe {k : Nat} {C F : Frame} {r : Role} {s : Signed}
    (g : Env k C F) (h : Read F r s) (p : Safe g) : denial (g.read h) = false := by
  cases g with
  | nil => have e := h.hit; simp at e
  | @cons f r' v rest =>
    rcases h with ⟨i, hit⟩
    cases i with
    | zero =>
      have e : r' = ⟨r,s⟩ := Option.some.inj hit
      cases e
      exact p.1
    | succ i => exact readSafe rest ⟨i,hit⟩ p.2
termination_by structural g

theorem denialLift {k : Nat} {C : Frame} {s : Signed} (v : Value k C s) (x : Row) :
    denial (v.lift x) = denial v := by
  cases v <;> try rfl
  case castP t v => exact denialLift v x
termination_by structural v

theorem safeLift {k : Nat} {C F : Frame} (g : Env k C F) (x : Row) (o : Safe g) :
    Safe (g.lift x) := by
  cases g with
  | nil => exact True.intro
  | cons v rest => exact ⟨(denialLift v x).trans o.1,safeLift rest x o.2⟩
termination_by structural g

theorem safePull {k : Nat} {C F D : Frame} (g : Env k C F) (m : ThinMap F D) (o : Safe g) :
    Safe (g.pull m) := by
  induction m with
  | nil => exact True.intro
  | cons h q ih => exact ⟨readSafe g h o,ih⟩

theorem safeSeed {k : Nat} (C : Frame) : Safe (Env.seed (k:=k) C) := by
  induction C with
  | nil => exact True.intro
  | cons a more ih => exact ⟨rfl,safeLift (Env.seed more) a ih⟩

theorem negativeSafe {k : Nat} {C : Frame} {a : E} (x : Value k C (neg a)) :
    denial x = false := by cases x <;> rfl

theorem execBetaT {k s : Nat} {C F : Frame} {r l : Role} {a w : E}
    (g : Env k C F) (o : Safe g) (p : Read F r (pos (.ap (.abs s a) w)))
    (K : SourceTree k (⟨l,pos (E.plug w 0 a)⟩::F)) :
    ∃ h, StockReadyAll.step (.exec (.betaT s a w l p K) g) = .go (.exec K h) ∧ Safe h :=
  ⟨_,rfl,⟨readSafe g p o,o⟩⟩

theorem execNotF {k : Nat} {C F : Frame} {r l : Role} {a : E}
    (g : Env k C F) (o : Safe g) (p : Read F r (neg (.neg a)))
    (K : SourceTree k (⟨l,pos a⟩::F)) :
    ∃ h, StockReadyAll.step (.exec (.notF a l p K) g) = .go (.exec K h) ∧ Safe h :=
  ⟨_,rfl,⟨rfl,o⟩⟩

theorem execAllT {k s : Nat} {C F : Frame} {r l : Role} {a w : E}
    (g : Env k C F) (o : Safe g) (p : Read F r (pos (.all s a)))
    (t : w.kind k [] = some (.obj s)) (K : SourceTree k (⟨l,pos (E.plug w 0 a)⟩::F)) :
    ∃ h, StockReadyAll.step (.exec (.allT s a w l p t K) g) = .go (.exec K h) ∧ Safe h :=
  ⟨_,rfl,⟨rfl,o⟩⟩

theorem execCut {k : Nat} {C F : Frame} {l r : Role} {a : E}
    (g : Env k C F) (o : Safe g) (ty : a.kind k [] = some .fm)
    (L : SourceTree k (⟨l,neg a⟩::F)) (P : SourceTree k (⟨r,pos a⟩::F)) :
    ∃ h, StockReadyAll.step (.exec (.cut a l r ty L P) g) = .go (.exec P h) ∧ Safe h :=
  ⟨_,rfl,⟨rfl,o⟩⟩

/-- Actual pair/split is safe when its pair came from the original AndF
constructor, with exactly two immediate suspend sources. An arbitrary
held pair does not satisfy this statement without further evidence. -/
theorem playAuthoredPairSplit {k : Nat} {C F G H : Frame} {l r x y : Role} {a b : E}
    (g : Env k C F) (o : Safe g) (gl : Env k C G) (gr : Env k C H)
    (L : SourceTree k (⟨l,neg a⟩::G)) (R : SourceTree k (⟨r,neg b⟩::H))
    (K : SourceTree k (⟨x,pos a⟩::⟨y,pos b⟩::F)) :
    ∃ h, StockReadyAll.step
      (.play (.pair (.suspend L gl) (.suspend R gr)) (.split K g) (.nil (E.conj a b))) =
      .go (.exec K h) ∧ Safe h :=
  ⟨_,rfl,⟨rfl,rfl,o⟩⟩

theorem playSuspend {k : Nat} {C F : Frame} {r : Role} {a : E}
    (g : Env k C F) (o : Safe g) (q : Value k C (neg a))
    (P : SourceTree k (⟨r,neg a⟩::F)) :
    ∃ h, StockReadyAll.step
      (.play (.suspend P g) q (.nil a)) = .go (.exec P h) ∧ Safe h := by
  -- Actual signedView may peel casts on q; its branch uses only a negative
  -- value with the right type on any such decomposition.
  unfold StockReadyAll.step StockReadyAll.playStep
  simp only [StockReadyAll.signedView]
  unfold StockReadyAll.heads
  exact ⟨_,rfl,⟨rfl,o⟩⟩

#print axioms readSafe
#print axioms execCut
#print axioms playAuthoredPairSplit
end StockLazyLexSafe
