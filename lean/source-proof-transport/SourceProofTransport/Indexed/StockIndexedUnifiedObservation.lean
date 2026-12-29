import SourceProofTransport.Indexed.StockIndexedUnifiedReads
import GuardedSequentEditor.Interaction.Play
import SourceProofTransport.Lazy.StockLazyUnifiedCommand
import SourceProofTransport.Common.TypedPartialObservation

set_option warningAsError true
set_option autoImplicit false

namespace StockIndexedUnifiedObservation
open RichGentzen RichGentzen.Signed RichGentzen.Internal StockIndexedCutTree
open StockIndexedCutTree.Full (ILine)
open StockLazyUnifiedCell
open StockLazyUnifiedCommand (Cmd)
open StockLazyUnifiedPlay (Action)
open TypedPartialObservation

universe u
variable {Code : Frame → Type u}

/-- The live code and capture at a selected control point. Having this
mount is not evidence that the next authored head requires material. -/
structure Mount (Code : Frame → Type u) (k : Nat) where
  ambient : Frame
  lexical : Frame
  code : Code lexical
  held : Env Code k ambient lexical

def fromCmd {k : Nat} {C : Frame} : Cmd Code k C → Option (Mount Code k)
  | .exec p g => some ⟨C,_,p,g⟩
  | .play .. | .arith .. | .retLine .. => none

inductive Arm where | sole | left | right deriving DecidableEq, Repr

def chosen {k : Nat} {C : Frame} (side : Arm) (out : Action Code k C) :
    Option (Mount Code k) :=
  match side,out with
  | .sole,.go j => fromCmd j
  | .sole,.andT _ _ _ _ _ j => fromCmd j
  | .sole,.fresh _ _ _ _ _ _ j => fromCmd j
  | .sole,.betaT _ _ _ _ _ j => fromCmd j
  | .sole,.betaF _ _ _ _ _ j => fromCmd j
  | .sole,.notT _ _ _ j => fromCmd j
  | .sole,.notF _ _ _ j => fromCmd j
  | .sole,.allT _ _ _ _ _ _ j => fromCmd j
  | .left,.andF _ _ _ _ _ l _ => fromCmd l
  | .right,.andF _ _ _ _ _ _ r => fromCmd r
  | _,_ => none

def lexicalRead {K : Type} {B : K → Type} {k : Nat} {C F : Frame} {r : Role} {m : Signed}
    (g : Env Code k C F) (rd : Read F r m) : Script B (Cell Code k C m) :=
  .ret (g.read rd)

theorem lexicalDoesNotDemand {K : Type} {B : K → Type} {k : Nat} {C F : Frame} {r : Role} {m : Signed}
    (g : Env Code k C F) (rd : Read F r m) (v : Valuation B) :
    run v (lexicalRead g rd) = ⟨[],.complete (g.read rd)⟩ := rfl

theorem liftedLexicalRead {K : Type} {B : K → Type} {k : Nat} {C F D : Frame}
    {r : Role} {m : Signed} (g : Env Code k C F) (lens : ThinMap F D) (rd : Read D r m)
    (bs : Frame) (v : Valuation B) :
    run v (lexicalRead ((StockIndexedUnifiedReads.envUnder g bs).pull lens) rd) =
      ⟨[],.complete (StockIndexedUnifiedReads.cellUnder
        (g.read (StockIndexedCutTree.AndGate.readParent lens rd)) bs)⟩ := by
  rw [lexicalDoesNotDemand,StockIndexedUnifiedReads.readUnderPull]

/-- The frontend must justify a material key at this exact mount;
mere type equality of a dormant source is not a demand. -/
abbrev Detector (Code : Frame → Type u) (k : Nat) {K : Type}
    (Demand : Mount Code k → K → Prop) :=
  (m : Mount Code k) → Option {q : K // Demand m q}

inductive Result (Code : Frame → Type) (k : Nat) {K : Type} (B : K → Type) : Type where
  | noEntry
  | symbolic : Mount Code k → Result Code k B
  | filled : (m : Mount Code k) → (q : K) → B q → Result Code k B

def askSelected {Code : Frame → Type} {K : Type} {B : K → Type} {k : Nat}
    {Demand : Mount Code k → K → Prop} (d : Detector Code k Demand) :
    Option (Mount Code k) → Script B (Result Code k B)
  | none => .ret .noEntry
  | some m =>
    match d m with
    | none => .ret (.symbolic m)
    | some q => .ask q.val (fun p => .ret (.filled m q.val p))

def observe {Code : Frame → Type} {K : Type} {B : K → Type} {k : Nat} {C : Frame}
    {Demand : Mount Code k → K → Prop}
    (d : Detector Code k Demand) (side : Arm) (out : Action Code k C) :
    Script B (Result Code k B) :=
  askSelected d (chosen side out)

theorem exactNoEntry {Code : Frame → Type} {K : Type} {B : K → Type} {k : Nat} {C : Frame}
    {Demand : Mount Code k → K → Prop}
    (d : Detector Code k Demand) (side : Arm) (out : Action Code k C)
    (same : chosen side out = none) (v : Valuation B) :
    run v (observe d side out) = ⟨[],.complete .noEntry⟩ :=
  congrArg (fun x => run v (askSelected d x)) same

theorem exactSourceOnly {Code : Frame → Type} {K : Type} {B : K → Type} {k : Nat} {C : Frame}
    {Demand : Mount Code k → K → Prop}
    (d : Detector Code k Demand) (side : Arm) (out : Action Code k C)
    (m : Mount Code k) (same : chosen side out = some m) (noMaterial : d m = none)
    (v : Valuation B) : run v (observe d side out) = ⟨[],.complete (.symbolic m)⟩ := by
  simp [observe,same,askSelected,noMaterial,run]

theorem exactPending {Code : Frame → Type} {K : Type} {B : K → Type} {k : Nat} {C : Frame}
    {Demand : Mount Code k → K → Prop}
    (d : Detector Code k Demand) (side : Arm) (out : Action Code k C)
    (m : Mount Code k) (same : chosen side out = some m) (q : {q : K // Demand m q})
    (issued : d m = some q) (v : Valuation B) (absent : v q.val = none) :
    run v (observe d side out) = ⟨[],.pending q.val (fun b => .ret (.filled m q.val b))⟩ := by
  simp [observe,same,askSelected,issued,run,absent]

theorem exactPublished {Code : Frame → Type} {K : Type} {B : K → Type} {k : Nat} {C : Frame}
    {Demand : Mount Code k → K → Prop}
    (d : Detector Code k Demand) (side : Arm) (out : Action Code k C)
    (m : Mount Code k) (same : chosen side out = some m) (q : {q : K // Demand m q})
    (issued : d m = some q) (v : Valuation B) (b : B q.val) (haveIt : v q.val = some b) :
    run v (observe d side out) = ⟨[⟨q.val,b⟩],.complete (.filled m q.val b)⟩ := by
  simp [observe,same,askSelected,issued,run,haveIt,TypedPartialObservation.push]

theorem noUnselectedBinary {Code : Frame → Type} {K : Type} {B : K → Type} {k : Nat} {C : Frame}
    {Demand : Mount Code k → K → Prop} {x : Role}
    (d : Detector Code k Demand) (v : Valuation B) (a b : E) (l r : Role)
    (focus : Read C x (neg (.conj a b))) (L : Cmd Code k (⟨l,neg a⟩::C))
    (R : Cmd Code k (⟨r,neg b⟩::C)) :
    run v (observe d .sole (.andF a b l r focus L R)) = ⟨[],.complete .noEntry⟩ := rfl

theorem siblingIrrelevant {Code : Frame → Type} {K : Type} {B : K → Type} {k : Nat} {C : Frame}
    {Demand : Mount Code k → K → Prop} {x : Role}
    (d : Detector Code k Demand) (v : Valuation B) (a b : E) (l r : Role)
    (focus : Read C x (neg (.conj a b))) (L : Cmd Code k (⟨l,neg a⟩::C))
    (R R' : Cmd Code k (⟨r,neg b⟩::C)) :
    run v (observe d .left (.andF a b l r focus L R)) =
      run v (observe d .left (.andF a b l r focus L R')) := rfl

def afterGo {k : Nat} {C : Frame} : Action Code k C → Option (Cmd Code k C)
  | .go a => some a
  | _ => none

theorem arithCapture {k : Nat} {C F : Frame} {x y : E}
    (d : ILine k F x y) (g : Env Code k C F) (j : Kont Code k C x y) (row : Row) :
    afterGo (StockLazyUnifiedPlay.arithStep d (g.lift row) (j.lift row)) =
      (afterGo (StockLazyUnifiedPlay.arithStep d g j)).map (fun m => StockIndexedUnifiedReads.Cmd.lift m row) := by
  cases d <;> simp only [StockLazyUnifiedPlay.arithStep,afterGo,Option.map_some,
    StockIndexedUnifiedReads.Cmd.lift,StockIndexedUnifiedReads.readLift,Cell.lift,Kont.lift,StockReadyAll.lineLift]

theorem returnedCapture {k : Nat} {C : Frame} {x y : E}
    (d : ILine k C x y) (j : Kont Code k C x y) (row : Row) :
    afterGo (StockLazyUnifiedPlay.retLineStep (StockReadyAll.lineLift d row) (j.lift row)) =
      (afterGo (StockLazyUnifiedPlay.retLineStep d j)).map (fun m => StockIndexedUnifiedReads.Cmd.lift m row) := by
  cases j <;> simp only [StockLazyUnifiedPlay.retLineStep,afterGo,Option.map_some,Option.map_none,
    StockIndexedUnifiedReads.Cmd.lift,Cell.lift,Kont.lift,StockReadyAll.lineLift]

#print axioms lexicalDoesNotDemand
#print axioms liftedLexicalRead
#print axioms exactPending
#print axioms exactPublished
#print axioms siblingIrrelevant
#print axioms arithCapture
#print axioms returnedCapture
end StockIndexedUnifiedObservation
