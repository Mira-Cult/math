import SourceProofTransport.Indexed.StockIndexedUnifiedFiniteWords

set_option warningAsError true
set_option autoImplicit false

namespace StockIndexedUnifiedPRPaintThin
open Aperture.Bridge Aperture.Code
open RichGentzen StockIndexedCutTree
open StockTheoryLeafEnvelope (Root)
open StockIndexedUnifiedPRScaffold (vec nodeCode pullPR run4 slots)
open StockIndexedUnifiedFiniteWords (ArenaWords frameWord codeWord envWords renWord captureWord commandWord)
open StockIndexedUnifiedPRPaint (pushPR runPush)
open StockIndexedUnifiedPRThin (actualThinStep)
open StockLazyUnifiedCell (Env)
open StockLazyUnifiedFront (Code revealHead Head)
open StockIndexedUnifiedBadPrefix (Cursor)
open StockIndexedUnifiedDeterministic (tryStep)
open StockArithmeticTerminal (badRoof)

def constant {n : Nat} : Nat → PR n
  | 0 => .zero
  | a+1 => inc (constant a)

theorem constantExact {n : Nat} (a : Nat) (args : Fin n → Nat) :
    (constant a).eval args = a := by
  induction a with
  | zero => rfl
  | succ a ih =>
    change (inc (constant a)).eval args = a+1
    rw [runInc,ih]

def vector2 {n : Nat} (a b : PR n) : PR n := pushPR a (pushPR b .zero)
def vector3 {n : Nat} (a b c : PR n) : PR n := pushPR a (vector2 b c)
def node2 {n : Nat} (tag : Nat) (a b : PR n) : PR n := pushPR (constant tag) (vector2 a b)
def node3 {n : Nat} (tag : Nat) (a b c : PR n) : PR n := pushPR (constant tag) (vector3 a b c)

theorem node2Exact {n : Nat} (tag : Nat) (a b : PR n) (args : Fin n → Nat) :
    (node2 tag a b).eval args = nodeCode tag [a.eval args,b.eval args] := by
  rw [node2,runPush,constantExact,vector2,runPush,runPush]
  rfl

theorem node3Exact {n : Nat} (tag : Nat) (a b c : PR n) (args : Fin n → Nat) :
    (node3 tag a b c).eval args = nodeCode tag [a.eval args,b.eval args,c.eval args] := by
  rw [node3,runPush,constantExact,vector3,vector2,runPush,runPush,runPush]
  rfl

def usePull {n : Nat} (width order env : PR n) : PR n :=
  .comp pullPR (Fin.cases width (Fin.cases width (Fin.cases order (fun _ => env))))

theorem usePullExact {n : Nat} (width order env : PR n) (args : Fin n → Nat) :
    (usePull width order env).eval args =
      run4 pullPR (width.eval args) (width.eval args) (order.eval args) (env.eval args) := by
  unfold usePull run4
  rw [PR.eval]
  congr 1
  funext i
  refine Fin.cases rfl ?_ i
  intro j
  refine Fin.cases rfl ?_ j
  intro f
  refine Fin.cases rfl ?_ f
  intro z
  exact Fin.cases rfl (fun q => Fin.elim0 q) z

/-- Finitely prepared input words: live ambient, destination lexical
frame, authored scope table, selected body code, and actual ordered
selected slots and captured cells. Provider opcodes are not invoked. -/
def paintedThinPR : PR 7 :=
  node3 85 (.proj 0)
    (node2 40 (.proj 2) (.proj 3))
    (node2 57 (.proj 1) (usePull (.proj 4) (.proj 5) (.proj 6)))

def run7 (f : PR 7) (a b c d e g h : Nat) : Nat :=
  f.eval (cons a (cons b (cons c (cons d (cons e (cons g (cons h Fin.elim0)))))))

theorem codedPaintedThin (ambient lexical rho body width order env : Nat) :
    run7 paintedThinPR ambient lexical rho body width order env =
      nodeCode 85 [ambient,nodeCode 40 [rho,body],
        nodeCode 57 [lexical,run4 pullPR width width order env]] := by
  unfold paintedThinPR run7
  rw [node3Exact,node2Exact,node2Exact,usePullExact]
  rfl

theorem slotsPaint {k : Nat} (rho : StockScopeReady.Ren k) {F D : Frame} (lens : ThinMap F D) :
    slots (StockScopeReady.thinMap rho lens) = slots lens := by
  induction lens with
  | nil => rfl
  | cons p t ih =>
    change p.slot :: slots (StockScopeReady.thinMap rho t) = p.slot :: slots t
    rw [ih]

/-- Exact finite coding of a real deterministic selected structural step.
The renamed frame is supplied by its typed source descriptor; each
formula in it is computable by the independent postorder paint fold.
Opaque arena handles remain exact references, not inferred by print. -/
theorem actualPaintThinWord {R : Root} {k : Nat} (hk : 1 < k) {C F D : Frame}
    (W : ArenaWords R k) (rho : StockScopeReady.Ren k) (control : Code R k F)
    (lens : ThinMap F D) (body : Code R k D)
    (g : Env (Code R k) k C (StockScopeReady.mapFrame rho F))
    (bad : badRoof (bracket C) = true)
    (head : revealHead hk control = .rule (.thin lens body)) :
    (tryStep hk (⟨C,.exec (.paint rho control) g,bad⟩ : Cursor R k)).map
      (fun t => commandWord W t.val.cmd) =
      some (run7 paintedThinPR (frameWord C) (frameWord (StockScopeReady.mapFrame rho D))
        (renWord rho) (codeWord W body) (slots lens).length (vec (slots lens)) (vec (envWords W g))) := by
  have liveHead : revealHead hk (.paint rho control) =
      .rule (.thin (StockScopeReady.thinMap rho lens) (.paint rho body)) := by
    simp only [revealHead,head,Head.paint]
    rfl
  let route := StockScopeReady.thinMap rho lens
  have act := actualThinStep hk (.paint rho control) g bad route (.paint rho body) liveHead
    (StockIndexedUnifiedFiniteWords.cellWord W)
  have observed := congrArg (Option.map (fun (t : Cursor R k) => commandWord W t.cmd)) act.1
  rw [Option.map_map] at observed
  refine observed.trans ?_
  apply congrArg some
  change nodeCode 85 [frameWord C,nodeCode 40 [renWord rho,codeWord W body],
    captureWord (StockScopeReady.mapFrame rho D) (envWords W (g.pull route))] = _
  rw [codedPaintedThin]
  have projected := act.2
  rw [← StockIndexedUnifiedFiniteWords.envWordsExact W g,
      ← StockIndexedUnifiedFiniteWords.envWordsExact W (g.pull route)] at projected
  have same : slots route = slots lens := slotsPaint rho lens
  rw [same] at projected
  rw [projected]
  rfl

#print axioms actualPaintThinWord
end StockIndexedUnifiedPRPaintThin
