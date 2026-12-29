import SourceProofTransport.Lazy.StockLazyUnifiedCommand
import SourceProofTransport.Indexed.StockIndexedAndGate

set_option warningAsError true
set_option autoImplicit false

namespace StockIndexedUnifiedReads
open RichGentzen RichGentzen.Signed RichGentzen.Internal StockIndexedCutTree
open StockIndexedCutTree.AndGate (readParent)
open StockLazyUnifiedCell
open StockLazyUnifiedCommand

universe u
variable {Code : Frame → Type u}

theorem readLift {k : Nat} {C F : Frame} {r : Role} {m : Signed}
    (g : Env Code k C F) (rd : Read F r m) (b : Row) :
    (g.lift b).read rd = (g.read rd).lift b := by
  cases g with
  | nil => have h := rd.hit; simp at h
  | @cons D row cur tail =>
    rcases rd with ⟨i,hit⟩
    cases i with
    | zero =>
      have e : row = ⟨r,m⟩ := Option.some.inj hit
      cases e
      rfl
    | succ i => exact readLift tail ⟨i,hit⟩ b
termination_by structural g

theorem readPull {k : Nat} {C F D : Frame} {r : Role} {m : Signed}
    (g : Env Code k C F) (lens : ThinMap F D) (rd : Read D r m) :
    (g.pull lens).read rd = g.read (readParent lens rd) := by
  cases lens with
  | nil => have h := rd.hit; simp at h
  | @cons role sign E q tail =>
    rcases rd with ⟨i,hit⟩
    cases i with
    | zero =>
      have e : (⟨role,sign⟩ : Row) = ⟨r,m⟩ := Option.some.inj hit
      cases e
      rfl
    | succ i => exact readPull g tail ⟨i,hit⟩
termination_by structural lens

theorem pullLift {k : Nat} {C F D : Frame}
    (g : Env Code k C F) (lens : ThinMap F D) (b : Row) :
    (g.pull lens).lift b = (g.lift b).pull lens := by
  induction lens with
  | nil => rfl
  | @cons role sign D q tail ih =>
    change Env.cons (r:=⟨role,sign⟩) ((g.read q).lift b) ((g.pull tail).lift b) =
      Env.cons (r:=⟨role,sign⟩) ((g.lift b).read q) ((g.lift b).pull tail)
    rw [readLift,ih]

def Cmd.lift {k : Nat} {C : Frame} (c : Cmd Code k C) (b : Row) : Cmd Code k (b::C) :=
  match c with
  | .exec p g => .exec p (g.lift b)
  | .play p q z => .play (p.lift b) (q.lift b) z
  | .arith d g j => .arith d (g.lift b) (j.lift b)
  | .retLine d j => .retLine (StockReadyAll.lineLift d b) (j.lift b)

theorem execLift {k : Nat} {C F : Frame}
    (i : Instr Code k F) (g : Env Code k C F) (b : Row) :
    exec i (g.lift b) = Cmd.lift (exec i g) b := by
  cases i <;> simp only [exec,Cmd.lift,Cell.lift,Env.lift,Kont.lift,readLift,pullLift]

def envUnder {k : Nat} {C F : Frame} (g : Env Code k C F) (bs : Frame) :
    Env Code k (bs++C) F :=
  match bs with
  | [] => g
  | b::tail => (envUnder g tail).lift b

def cellUnder {k : Nat} {C : Frame} {m : Signed} (v : Cell Code k C m) (bs : Frame) :
    Cell Code k (bs++C) m :=
  match bs with
  | [] => v
  | b::tail => (cellUnder v tail).lift b

def cmdUnder {k : Nat} {C : Frame} (c : Cmd Code k C) (bs : Frame) :
    Cmd Code k (bs++C) :=
  match bs with
  | [] => c
  | b::tail => Cmd.lift (cmdUnder c tail) b

theorem readUnderPull {k : Nat} {C F D : Frame} {r : Role} {m : Signed}
    (g : Env Code k C F) (lens : ThinMap F D) (rd : Read D r m) (bs : Frame) :
    ((envUnder g bs).pull lens).read rd = cellUnder (g.read (readParent lens rd)) bs := by
  rw [readPull]
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    change ((envUnder g bs).lift b).read (readParent lens rd) =
      (cellUnder (g.read (readParent lens rd)) bs).lift b
    rw [readLift,ih]

theorem execUnder {k : Nat} {C F : Frame}
    (i : Instr Code k F) (g : Env Code k C F) (bs : Frame) :
    exec i (envUnder g bs) = cmdUnder (exec i g) bs := by
  induction bs with
  | nil => rfl
  | cons b rest ih =>
    change exec i ((envUnder g rest).lift b) = Cmd.lift (cmdUnder (exec i g) rest) b
    rw [execLift,ih]

abbrev Port (F : Frame) := (r : Role) × (m : Signed) × Read F r m

def one {F : Frame} {r : Role} {m : Signed} (rd : Read F r m) : Port F := ⟨r,m,rd⟩

/-- These are the direct principal reads of the actual Exec clause.
Thin is structural routing, Cut captures without a read, and an
arithmetic derivation is not evaluated until its later arith step. -/
def principals {k : Nat} {F : Frame} : Instr Code k F → List (Port F)
  | .thin .. | .cut .. | .impossible .. => []
  | .andT _ _ _ _ q _ => [one q]
  | .andF _ _ _ _ q _ _ => [one q]
  | .fresh _ _ _ _ q _ _ => [one q]
  | .notT _ _ q _ => [one q]
  | .notF _ _ q _ => [one q]
  | .allT _ _ _ _ q _ _ => [one q]
  | .betaT _ _ _ _ q _ => [one q]
  | .betaF _ _ _ _ q _ => [one q]
  | .bot q => [one q]
  | .ident _ _ p q => [one p,one q]
  | .clashE _ q => [one q]

def rehost {F D : Frame} (lens : ThinMap F D) (x : Port D) : Port F :=
  ⟨x.1,x.2.1,readParent lens x.2.2⟩

def selected {k : Nat} {C F : Frame} (g : Env Code k C F) (x : Port F) :
    Cell Code k C x.2.1 :=
  g.read x.2.2

theorem eachPrincipalRetained {k : Nat} {C F D : Frame} (i : Instr Code k D)
    (g : Env Code k C F) (lens : ThinMap F D) (bs : Frame) (s : Port D)
    (_picked : s ∈ principals i) :
    selected ((envUnder g bs).pull lens) s = cellUnder (selected g (rehost lens s)) bs :=
  readUnderPull g lens s.2.2 bs

#print axioms readLift
#print axioms readPull
#print axioms execUnder
#print axioms eachPrincipalRetained
end StockIndexedUnifiedReads
