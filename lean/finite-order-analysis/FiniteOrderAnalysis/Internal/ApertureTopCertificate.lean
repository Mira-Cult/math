import FiniteOrderAnalysis.Internal.ApertureRecInvariants

/-!
Actual proof syntax for a strict order of type ω+1. The source
argument does not assume the stream is computable or use choice.
-/
namespace Aperture.LK
open Z3Source Bridge Formula
local infixl:65 " +: " => plus
local infixl:40 " >>: " => trans

def edge (y x : N) := relation topOrder y x (s z)
def value (g : R) (i a : N) := mem (code i a) g

def valid (g : R) :=
  both (allN fun i => someN (value g i))
    (allN fun i => allN fun x => allN fun y =>
      thenF (both (value g i x) (value g i y)) (eq x y))

def bad (g : R) (i x y : N) :=
  both (value g i x) (both (value g (s i) y) (no (edge y x)))

def fails (g : R) := someN fun i => someN fun x => someN (bad g i x)

def stop (g : R) (i x y : N) (a b e : D) :=
  exI (fun j => someN fun u => someN (bad g j u)) i
    (exI (fun u => someN (bad g i u)) x
      (exI (bad g i x) y (pair a (pair b e))))

-- Induct on an upper bound k=x+t for an arbitrary *positive* entry x.
-- A good next edge reveals a smaller positive entry, hence a new bound.
def below (g : R) (k : N) := allN fun i => allN fun x => allN fun t =>
  thenF (value g i x) (thenF (pos x) (thenF (eq k (x +: t)) (fails g)))

def boundedFailure (g : R) (total dec sl aa cmp : D) :=
  inductionOn (below g)
    (allI fun _i => allI fun x => allI fun t =>
      given (value g _i x) fun _ =>
      given (pos x) fun hx =>
      given (eq z (x +: t)) fun hb =>
        splitOn (atN dec x)
          (fun e => absurd (fails g) hx e)
          (fun l => exE l fun a e =>
            absurd (fails g) (snz (a +: t))
              (sym (hb >>: congr (fun u => u +: t) e >>: at2 sl a t))))
    (fun k ih => allI fun i => allI fun x => allI fun t =>
      given (value g i x) fun hxi =>
      given (pos x) fun hx =>
      given (eq (s k) (x +: t)) fun hb =>
        exE (atN total (s i)) fun y hy =>
          splitOn (casesOn (edge y x))
            (fun good => save (mp (at2 cmp y x) good) fun parts =>
              splitOn (snd parts)
                (fun e => absurd (fails g) hx e)
                (fun sm => exE sm fun d hd =>
                  let w := y +: (d +: t)
                  let line := hb >>: congr (fun u => u +: t) hd >>:
                    at3 aa y (s d) t >>: congr (fun u => y +: u) (at2 sl d t) >>:
                    addS y (d +: t)
                  mp (mp (mp (at3 ih (s i) y (d +: t)) hy) (fst parts))
                    (injS k w line)))
            (fun e => stop g i x y hxi hy e))

-- The first entry might be the exceptional top 0. Handle its first
-- outgoing edge separately. Uniqueness is not needed.
def answer (g : R) (total dec sl aa cmp : D) :=
  save (boundedFailure g total dec sl aa cmp) fun bounded =>
  exE (atN total z) fun x hx =>
  exE (atN total (s z)) fun y hy =>
    splitOn (casesOn (edge y x))
      (fun e =>
        let posY := fst (mp (at2 cmp y x) e)
        mp (mp (mp (at4 bounded y (s z) y z) hy) posY) (sym (az y)))
      (fun e => stop g z x y hx hy e)

def injectivePair : F := allN fun x => allN fun y => allN fun i => allN fun j =>
  thenF (eq (code x y) (code i j)) (both (eq x i) (eq y j))

def consequence : F := allN fun a => allN fun b =>
  thenF (edge a b) (both (pos a) (either (eq b z) (less a b)))

def needPair := injectivePair ⟨0,0,[]⟩
def needEdge := consequence ⟨0,0,[]⟩
def goal := WO (formula topOrder)

def underOne (a : Fm) (k : D → D) : Pf :=
  (k (useAt 0) ⟨0,0,[a]⟩).2.pf

def first : Pf := closed pairAx
def middle : Pf := underOne needPair topFrom
def last : Pf := underOne needEdge fun cmp =>
  save (includeClosed decompose) fun dec =>
  save (includeClosed succLeft) fun sl =>
  save (includeClosed assoc) fun aa =>
  realI fun g => given (valid g) fun h => answer g (fst h) dec sl aa cmp

def certificate : Pf :=
  cutIn needEdge goal (cutIn needPair needEdge first middle) last

def target : Seq := ⟨[],[goal]⟩

-- Keep the expensive reductions separate. The only bridge between them
-- is this ordinary source cut, not a new source axiom.
theorem glue {c : Ctx} {a b : Fm} {p q : Pf}
    (okA : a.wf c = true) (okB : b.wf c = true)
    (hp : infer c p = some ⟨[],[a]⟩)
    (hq : infer c q = some ⟨[a],[b]⟩) :
    infer c (cutIn a b p q) = some ⟨[],[b]⟩ := by
  simp [cutIn, infer, okA, okB, hp, hq, insertAt?]

set_option maxHeartbeats 8000000
set_option maxRecDepth 50000

theorem checkedPair : infer Ctx.z2 first = some ⟨[],[needPair]⟩ := by decide +kernel
theorem checkedEdge : infer Ctx.z2 middle = some ⟨[needPair],[needEdge]⟩ := by decide +kernel
theorem checkedEnd : infer Ctx.z2 last = some ⟨[needEdge],[goal]⟩ := by decide +kernel

theorem checkedTwo : infer Ctx.z2 certificate = some target := by
  have wfA : needPair.wf Ctx.z2 = true := by decide +kernel
  have wfB : needEdge.wf Ctx.z2 = true := by decide +kernel
  have wfG : goal.wf Ctx.z2 = true := by decide +kernel
  exact @glue Ctx.z2 needEdge goal (cutIn needPair needEdge first middle) last wfB wfG
    (@glue Ctx.z2 needPair needEdge first middle wfA wfB checkedPair checkedEdge) checkedEnd

theorem checked : infer Ctx.z3 certificate = some target :=
  @infer_embedNext Ctx.z2 certificate target checkedTwo

#print axioms checkedTwo
#print axioms checked

end Aperture.LK

