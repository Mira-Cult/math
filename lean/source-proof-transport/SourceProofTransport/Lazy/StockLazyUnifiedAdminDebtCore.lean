import GuardedSequentEditor.Interaction.Play
import SourceProofTransport.Lazy.StockLazyUnifiedCommand

set_option warningAsError true

namespace StockLazyUnifiedAdminDebt
open RichGentzen RichGentzen.Signed RichGentzen.Internal StockIndexedCutTree
open StockIndexedCutTree.Full (ILine)
open StockLazyUnifiedCell StockLazyUnifiedCommand StockLazyUnifiedPlay

universe u
variable {Code : Frame → Type u} {k : Nat}

/-- Arithmetic is charged with the actual typed existing lexical read
profile, not a guessed uniform number for a hypothesis. -/
def line {F : Frame} {x y : E} (ρ : List Nat) : ILine k F x y → Nat
  | .hyp _ _ r => 2 + ρ[r.slot]?.getD 0
  | .sym p | .succ p | .inj _ _ p => 2 + line ρ p
  | .trans p q | .add p q | .mul p q => 3 + line ρ p + line ρ q
  | _ => 1
termination_by structural d => d

mutual
def cell {C : Frame} {m : Signed} (v : Cell Code k C m) : Nat :=
  match v with
  | .neutral _ | .clos .. | .family .. | .split .. | .line _ | .stop => 0
  | .takeLine j => 1 + kont j
  | .pair p q => 1 + cell p + cell q
  | .deny p | .affirm p | .request _ _ p => 1 + cell p
  | .negOut p | .posOut p | .specOut _ _ p => 2 + cell p
  | .castP _ p | .castN _ p => cell p
termination_by structural v

def env {C F : Frame} (g : Env Code k C F) : List Nat :=
  match g with
  | .nil => []
  | .cons p t => cell p :: env t
termination_by structural g

def kont {C : Frame} {x y : E} (j : Kont Code k C x y) : Nat :=
  match j with
  | .use w => 1 + cell w
  | .refute _ => 1
  | .sym t | .succ t | .inj t => 1 + kont t
  | .transL d g t | .addL d g t | .mulL d g t => 2 + line (env g) d + kont t
  | .transR _ t | .addR _ t | .mulR _ t => 1 + kont t
termination_by structural j
end

def play {C : Frame} {a b : E} (p : Cell Code k C (pos a)) (q : Cell Code k C (neg b)) : Nat :=
  cell p + cell q

def command {C : Frame} (x : Cmd Code k C) : Nat :=
  match x with
  | .exec _ _ => 0
  | .play p q _ => play p q
  | .arith d g j => line (env g) d + kont j
  | .retLine _ j => kont j

theorem exactRead {C F : Frame} (g : Env Code k C F) {r : Role} {m : Signed}
    (h : Read F r m) : (env g)[h.slot]?.getD 0 = cell (g.read h) := by
  cases g with
  | nil => have bad := h.hit; simp at bad
  | @cons f row p t =>
    rcases h with ⟨i,hit⟩
    cases i with
    | zero =>
      have e : row = ⟨r,m⟩ := Option.some.inj hit
      cases e
      rfl
    | succ i => exact exactRead t ⟨i,hit⟩
termination_by structural g

mutual
theorem cellLift {C : Frame} {m : Signed} (v : Cell Code k C m) (b : Row) :
    cell (v.lift b) = cell v :=
  match v with
  | .neutral _ | .clos .. | .family .. | .split .. | .line _ | .stop => rfl
  | .takeLine j => congrArg (1+·) (kontLift j b)
  | .pair u w =>
    (congrArg (fun n => 1+n+cell (w.lift b)) (cellLift u b)).trans
      (congrArg (fun n => 1+cell u+n) (cellLift w b))
  | .deny q => congrArg (1+·) (cellLift q b)
  | .affirm q => congrArg (1+·) (cellLift q b)
  | .request _ _ q => congrArg (1+·) (cellLift q b)
  | .posOut q => congrArg (2+·) (cellLift q b)
  | .negOut q => congrArg (2+·) (cellLift q b)
  | .specOut _ _ q => congrArg (2+·) (cellLift q b)
  | .castP _ q => cellLift q b
  | .castN _ q => cellLift q b
termination_by structural v

theorem envLift {C F : Frame} (g : Env Code k C F) (b : Row) :
    env (g.lift b) = env g :=
  match g with
  | .nil => rfl
  | .cons p t =>
    (congrArg (fun h => h :: env (t.lift b)) (cellLift p b)).trans
      (congrArg (fun tail => cell p :: tail) (envLift t b))
termination_by structural g

theorem kontLift {C : Frame} {x y : E} (j : Kont Code k C x y) (b : Row) :
    kont (j.lift b) = kont j :=
  match j with
  | .use q => congrArg (1+·) (cellLift q b)
  | .refute _ => rfl
  | .sym t | .succ t | .inj t | .transR _ t | .addR _ t | .mulR _ t =>
    congrArg (1+·) (kontLift t b)
  | .transL d g t | .addL d g t | .mulL d g t =>
    (congrArg (fun K => 2+line K d+kont (t.lift b)) (envLift g b)).trans
      (congrArg (fun n => 2+line (env g) d+n) (kontLift t b))
termination_by structural j
end

theorem viewExact {C : Frame} {m : Signed} (p : Cell Code k C m) :
    (match m,signedView p with
      | .pos _, d => cell d.head.value
      | .neg _, d => cell d.head.value) = cell p := by
  cases p
  case neutral => cases m <;> rfl
  case castP z p => exact viewExact p
  case castN z p => exact viewExact p
  all_goals rfl
termination_by structural p

theorem positiveView {C : Frame} {a : E} (p : Cell Code k C (pos a)) :
    cell (signedView p).head.value = cell p := viewExact p

theorem negativeView {C : Frame} {a : E} (p : Cell Code k C (neg a)) :
    cell (signedView p).head.value = cell p := viewExact p

#print axioms exactRead
#print axioms cellLift
#print axioms viewExact
end StockLazyUnifiedAdminDebt
