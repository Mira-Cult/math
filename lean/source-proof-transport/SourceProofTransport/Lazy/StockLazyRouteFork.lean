import SourceProofTransport.Lazy.StockLazyRouteEnv

set_option warningAsError true

namespace StockLazyRouteFork
open Z3Source RichGentzen RichGentzen.Signed RichGentzen.Internal StockIndexedCutTree
open StockTheoryLeafEnvelope (Root)
open StockLazyShellLocal StockLazyLogicalPlan
open StockCanonicalArc (Op Hop)
open StockLazyRouteEnv

structure Fork (R : Root) (k : Nat) (C F : Frame) (site : Site)
    (tag : Nat) (a b : E) where
  role : Role
  selected : Read F role (neg (.conj a b))
  env : StockReadyAll.Env k C F
  actualRole : Role
  actual : Read C actualRole (neg (.conj a b))
  authentic : env.read selected = .neutral actual
  leftIndex : Option Nat
  rightIndex : Option Nat
  leftPaid : PaidHop k site tag F (⟨.andF1 a b,leftIndex⟩ : Hop)
  rightPaid : PaidHop k site tag F (⟨.andF2 a b,rightIndex⟩ : Hop)
  leftOnPort : leftIndex = some selected.slot
  rightOnPort : rightIndex = some selected.slot
  left : StockLazyLogicalExec.State R k site (tag+1)
       (Grow site tag F (⟨.andF1 a b,leftIndex⟩ : Hop))
  right : StockLazyLogicalExec.State R k site (tag+1)
       (Grow site tag F (⟨.andF2 a b,rightIndex⟩ : Hop))

def Branch (R : Root) (k : Nat) (site : Site) (tag : Nat) :=
  (C : Frame) × (F : Frame) × Running R k C site (tag+1) F

def Fork.branch {R : Root} {k : Nat} {C F : Frame} {site : Site} {tag : Nat} {a b : E}
    (p : Fork R k C F site tag a b) : Bool → Branch R k site tag
  | false =>
    let x : Row := ⟨StockReadyAll.newRole C p.actualRole 0,neg a⟩
    ⟨x::C,_,⟨p.left,.cons (.neutral ⟨0,rfl⟩) (p.env.lift x)⟩⟩
  | true =>
    let x : Row := ⟨StockReadyAll.newRole C p.actualRole 1,neg b⟩
    ⟨x::C,_,⟨p.right,.cons (.neutral ⟨0,rfl⟩) (p.env.lift x)⟩⟩

/-- Ordinary proof mode retains both source obligations. The semantic
bad-roof mode takes exactly one, by the actual ordered neutral. -/
def Fork.proofJobs {R : Root} {k : Nat} {C F : Frame} {site : Site} {tag : Nat} {a b : E}
    (p : Fork R k C F site tag a b) :
    Branch R k site tag × Branch R k site tag := (p.branch false,p.branch true)

open StockArithmeticTerminal (bad badRoof badCons badNegative)
def Fork.badJob {R : Root} {k : Nat} {C F : Frame} {site : Site} {tag : Nat} {a b : E}
    (p : Fork R k C F site tag a b) (old : badRoof (bracket C) = true) :
    {j : Branch R k site tag // badRoof (bracket j.1) = true} :=
  if h : bad b = true then
    ⟨p.branch true,badCons old h⟩
  else
    have pair : (bad a || bad b) = true := badNegative old p.actual.mem
    have left : bad a = true := (Bool.or_eq_true_iff.mp pair).resolve_right h
    ⟨p.branch false,badCons old left⟩

theorem Fork.badJob_retains_real_choice
    {R : Root} {k : Nat} {C F : Frame} {site : Site} {tag : Nat} {a b : E}
    (p : Fork R k C F site tag a b) (old : badRoof (bracket C) = true) :
    (p.badJob old).1 = (if bad b then p.proofJobs.2 else p.proofJobs.1) := by
  by_cases h : bad b = true <;> simp [Fork.badJob,Fork.proofJobs,h]

/-- Exactly the v2 emitted ambient frames and neutral operand reads after
a real pair meets the actual neutral negative. It never asserts that a
negOut is neutral, nor materializes either resumed branch. -/
theorem v2_neutral_pair {k : Nat} {C : Frame} {a b : E} {r : Role}
    (h : Read C r (neg (.conj a b))) (u : StockReadyAll.Value k C (pos a))
    (v : StockReadyAll.Value k C (pos b)) :
    StockReadyAll.step (.play (.pair u v) (.neutral h) (.nil (E.conj a b))) =
      let l := StockReadyAll.newRole C r 0
      let q := StockReadyAll.newRole C r 1
      .andF a b l q h
        (.play (u.lift ⟨l,neg a⟩) (.neutral ⟨0,rfl⟩) (.nil a))
        (.play (v.lift ⟨q,neg b⟩) (.neutral ⟨0,rfl⟩) (.nil b)) := rfl


def armOp (a b : E) : Bool → Op
  | false => .andF1 a b
  | true => .andF2 a b

structure Arm (R : Root) (k : Nat) (F : Frame) (site : Site) (tag : Nat) (a b : E) (q : Bool) where
  index : Option Nat
  paid : PaidHop k site tag F (⟨armOp a b q,index⟩ : Hop)
  tail : StockLazyLogicalExec.State R k site (tag+1) (Grow site tag F (⟨armOp a b q,index⟩ : Hop))

def Arm.ofRoute {R : Root} {k : Nat} {F : Frame} {site : Site} {tag : Nat} {a b : E}
    (q : Bool) (s : StockLazyLogicalExec.State R k site tag F) :
    Option (Arm R k F site tag a b q) := by
  cases st : StockLazyLogicalExec.step s with
  | atBody _ => exact none
  | @advance h p tail =>
    rcases h with ⟨op,i⟩
    if e : op = armOp a b q then
      subst op
      exact some ⟨i,p,tail⟩
    else exact none

theorem principalRead_slot {C : Frame} {h : Hop} (v : StockLazyLogicalPlan.Port C h)
    {m : Signed} (e : h.op.principal = some m) :
    h.principal = some (principalRead v e).2.slot := by
  cases v with
  | free _ no => simp [no] at e
  | found _ m r atSlot same rd rslot =>
    cases Option.some.inj (same.symm.trans e)
    exact atSlot.trans (congrArg some rslot.symm)

/-- Build the two-arm decision only from the checked original selected
source head and its two ordered body routes. Failure never calls their
providers and does not alter the captured environment. -/
def fromHead {R : Root} {k : Nat} {C F : Frame} {u : Handle R k F} {a b : E}
    (z : SealedHead R k F u) (g : StockReadyAll.Env k C F) :
    Option (Fork R k C F u.source.path 0 a b) := do
  let ⟨_,l⟩ ← z.suspended.choose 0
  let ⟨_,r⟩ ← z.suspended.choose 1
  let L ← Arm.ofRoute (a:=a) (b:=b) false (StockLazyLogicalExec.state l)
  let R ← Arm.ofRoute (a:=a) (b:=b) true (StockLazyLogicalExec.state r)
  let s := principalRead L.paid.focus (m:=neg (.conj a b)) rfl
  let lSlot := principalRead_slot L.paid.focus (m:=neg (.conj a b)) rfl
  if both : R.index = some s.2.slot then
    match actual : g.read s.2 with
    | .neutral h => some ⟨s.1,s.2,g,_,h,actual,L.index,R.index,L.paid,R.paid,lSlot,both,L.tail,R.tail⟩
    | _ => none
  else none

namespace Smoke
open StockLazyLogicalPlan.Smoke

def literal : Pf := .andR (.eqRefl .nat (.num .zero)) (.eqRefl .nat (.num .zero))
def root : Root := ⟨Ctx.empty 2,literal⟩
def eqf : Fm := .eq .nat (.num .zero) (.num .zero)
def goal : Z3Source.Seq := ⟨[],[.and eqf eqf]⟩
def authored := rootHandle root goal rfl (by decide)
def prepared :=
  (prepare authored).bind fun h =>
    fromHead (a:=form (StockTheoryLeafEnvelope.nominal []) eqf)
      (b:=form (StockTheoryLeafEnvelope.nominal []) eqf) h (StockReadyAll.Env.seed _)

def addresses : Option (Site × Site × Nat × Nat) := prepared.map fun p =>
  (p.left.body.h.source.path,p.right.body.h.source.path,p.selected.slot,p.actual.slot)

/-- Both dormant equal-print children stay separately ordered until a
real ambient or proof-mode branch is selected. -/
example : addresses = some ([0],[1],0,0) := by decide

end Smoke

#print axioms Fork.badJob_retains_real_choice
#print axioms v2_neutral_pair
end StockLazyRouteFork
