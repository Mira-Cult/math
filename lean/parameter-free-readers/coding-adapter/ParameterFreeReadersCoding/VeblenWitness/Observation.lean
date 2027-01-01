import ParameterFreeReadersCoding.VeblenWitness.Semantics

namespace ParameterFreeReaders.VeblenWitness
open ParameterFreeReaders.Stream
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 1000000

/-- Reading the observer along an arbitrary numerical stream. A successor
draw is ignored; a limit draw selects a delayed branch. -/
def OShape.endIndex (t : OShape) (g : Nat→Nat) (q : Nat) : Nat :=
  match t with
  | .zero => q
  | .succ t => t.endIndex g (q+1)
  | .lim f => (f (g q)).endIndex g (q+1)

def SuspRep (t : OShape) (v : Value) : Prop :=
  ∀ g q n, Apply recurringOp g v (.num n) q (.num 0) (t.endIndex g q)

def suspSuccBody : Term := .lam (.app (.var 1) .draw)
def suspLimBody : Term := .lam (.app (.app (.var 1) .draw) (.num 0))

theorem suspZeroExact : suspZero.term = .lam (.num 0) := rfl
theorem suspSuccExact : suspSucc.term = .lam suspSuccBody := rfl
theorem suspLimitExact : suspLimit.term = .lam suspLimBody := rfl

theorem suspZeroRep (e : List Value) : SuspRep .zero (.lam (.num 0) e) :=
  fun _ _ _ => Apply.beta Eval.num

theorem suspSuccFn (e : List Value) :
    RealFn SuspRep SuspRep OShape.succ (.lam suspSuccBody e) := by
  intro t v ht
  refine ⟨_,Quiet.beta (Quiet.lam _ _),?_⟩
  intro g q n
  exact Apply.beta (Eval.app (Eval.var rfl) Eval.draw (ht g (q+1) (g q)))

theorem suspLimitFn (e : List Value) :
    RealFn (RealFn NatRep SuspRep) SuspRep OShape.lim (.lam suspLimBody e) := by
  intro f vf hf
  refine ⟨_,Quiet.beta (Quiet.lam _ _),?_⟩
  intro g q n
  obtain ⟨u,hu,hru⟩ := hf (g q) (.num (g q)) rfl
  exact Apply.beta (Eval.app (Eval.app (Eval.var rfl) Eval.draw (hu g (q+1)))
    Eval.num (hru g (q+1) 0))

theorem OShape.foldSelf (t : OShape) : t.fold .zero .succ .lim = t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [OShape.fold,ih]
  | lim f ih =>
    change OShape.lim (fun n=>(f n).fold .zero .succ .lim) = OShape.lim f
    congr 1
    funext n
    exact ih n

def observeBody : Term :=
  .app (folds (.var 0) suspZero.term suspSucc.term suspLimit.term) (.num 0)
theorem observeExact : observeTree.term = .lam observeBody := rfl

theorem observeApply {t : OShape} {v : Value} (ht : Represents t v) (e : List Value)
    (g : Nat→Nat) (q : Nat) :
    Apply recurringOp g (.lam observeBody e) v q (.num 0) (t.endIndex g q) := by
  let env := v::e
  obtain ⟨w,hw,hwr⟩ := ht OShape SuspRep .zero .succ .lim
    (.lam (.num 0) env) (.lam suspSuccBody env) (.lam suspLimBody env)
    (suspZeroRep env) (suspSuccFn env) (suspLimitFn env)
  rw [OShape.foldSelf] at hwr
  have he : Quiet (folds (.var 0) suspZero.term suspSucc.term suspLimit.term) env w :=
    hw.quiet (Quiet.var rfl) (suspZeroExact ▸ Quiet.lam _ _)
      (suspSuccExact ▸ Quiet.lam _ _) (suspLimitExact ▸ Quiet.lam _ _)
  exact Apply.beta (Eval.app (he g q) Eval.num (hwr g q 0))

theorem gammaProgramEval (g : Nat→Nat) (q : Nat) :
    Eval recurringOp g gammaProgram.term [] q (.num 0) (gammaShape.endIndex g q) := by
  obtain ⟨v,hv,hvr⟩ := gammaRep []
  exact Eval.app ((observeExact ▸ Quiet.lam _ _) g q) (hv g q) (observeApply hvr [] g q)

theorem gammaSuccProgramEval (g : Nat→Nat) (q : Nat) :
    Eval recurringOp g gammaSuccProgram.term [] q (.num 0)
      ((OShape.succ gammaShape).endIndex g q) := by
  obtain ⟨v,hv,hvr⟩ := gammaSuccRep []
  exact Eval.app ((observeExact ▸ Quiet.lam _ _) g q) (hv g q) (observeApply hvr [] g q)

#print axioms gammaProgramEval
#print axioms gammaSuccProgramEval
end ParameterFreeReaders.VeblenWitness
