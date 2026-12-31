import NativeQueryComputability.SourceWalkSyntax
import ArithmeticCodingMathlib.ComputableListFold

/-! A bounded deterministic stack implementation of the original
Stock proof tree walk. All local operations are merely computable;
the source-code bound provides termination independently of those
operations. This is the data-producing analogue of the published
PRDescent Kit.walk's source traversal. -/
namespace NativeQuery.NumericTreeWalk
open Aperture.ComputabilityBridge Aperture.Graded.PrimitiveDescent.Index
variable {Env Out : Type}
structure Shape where
  hasChild : Nat→Bool
  isBinary : Nat→Bool
  firstCode : Nat→Nat
  secondCode : Nat→Nat
  childPrim : Primrec hasChild
  binaryPrim : Primrec isBinary
  firstCodePrim : Primrec firstCode
  secondCodePrim : Primrec secondCode
  sumBound : ∀ n, hasChild n=true → firstCode n+secondCode n+3≤n

theorem Shape.childBound (t : Shape) (n : Nat) (h : t.hasChild n=true) :
    t.firstCode n<n ∧ t.secondCode n<n := by have := t.sumBound n h; omega

variable (shape : Shape)

structure Kit (Env Out : Type) where
  first : Env→Nat→Env
  second : Env→Nat→Env
  finish : Env→Nat→Out→Out→Out
  empty : Out

structure Effective [Primcodable Env] [Primcodable Out] (k : Kit Env Out) : Prop where
  first : Computable₂ k.first
  second : Computable₂ k.second
  finish : Computable (fun p : Env×Nat×Out×Out=>k.finish p.1 p.2.1 p.2.2.1 p.2.2.2)

def walk (k : Kit Env Out) (e : Env) (n : Nat) : Out :=
  if _h: shape.hasChild n then
    let p := walk k (k.first e n) (shape.firstCode n)
    let q := if shape.isBinary n then walk k (k.second e n) (shape.secondCode n) else k.empty
    k.finish e n p q
  else k.finish e n k.empty k.empty
termination_by n
decreasing_by
  · exact (shape.childBound n _h).1
  · exact (shape.childBound n _h).2

abbrev Task (Env : Type) := Nat×Env×Nat
abbrev State (Env Out : Type) := List (Task Env)×List Out

def visit (e : Env) (n : Nat) : Task Env := (0,e,n)
def finish1 (e : Env) (n : Nat) : Task Env := (1,e,n)
def finish2 (e : Env) (n : Nat) : Task Env := (2,e,n)

def taskStep (k : Kit Env Out) (s : State Env Out) (t : Task Env) : State Env Out :=
  let e:=t.2.1; let n:=t.2.2; let rest:=s.1; let vs:=s.2
  if t.1=0 then
    if shape.hasChild n then
      if shape.isBinary n then (visit (k.first e n) (shape.firstCode n)::visit (k.second e n) (shape.secondCode n)::finish2 e n::rest,vs)
      else (visit (k.first e n) (shape.firstCode n)::finish1 e n::rest,vs)
    else (rest,k.finish e n k.empty k.empty::vs)
  else if t.1=1 then (rest,k.finish e n (vs.headD k.empty) k.empty::vs.tail)
  else (rest,k.finish e n (vs.tail.headD k.empty) (vs.headD k.empty)::vs.tail.tail)

def step (k : Kit Env Out) (s : State Env Out) : State Env Out :=
  match s.1 with | []=>s | t::ts=>taskStep shape k (ts,s.2) t

def run (k : Kit Env Out) (n : Nat) (s : State Env Out) : State Env Out :=
  Nat.rec s (fun _ v=>step shape k v) n

theorem runEnd (k : Kit Env Out) (n : Nat) (s : State Env Out) : run shape k (n+1) s=step shape k (run shape k n s) := rfl
theorem runOne (k : Kit Env Out) (s : State Env Out) : run shape k 1 s=step shape k s := rfl

theorem runAdd (k : Kit Env Out) (m n : Nat) (s : State Env Out) :
    run shape k (m+n) s=run shape k n (run shape k m s) := by
  induction n with
  | zero=>rfl
  | succ n ih=>rw [Nat.add_succ,runEnd,runEnd,ih]

def count (n : Nat) : Nat :=
  if _h:shape.hasChild n then 2+count (shape.firstCode n)+(if shape.isBinary n then count (shape.secondCode n) else 0) else 1
termination_by n
decreasing_by
  · exact (shape.childBound n _h).1
  · exact (shape.childBound n _h).2

theorem countLe (n : Nat) : count shape n≤n+1 := by
  induction n using Nat.strongRecOn with
  | ind n ih=>
    rw [count]
    by_cases h : shape.hasChild n=true
    · have p := ih _ (shape.childBound n h).1
      have q := ih _ (shape.childBound n h).2
      have hsum := shape.sumBound n h
      simp only [h,dite_true]
      split <;> omega
    · simp [h]

theorem walkRun (k : Kit Env Out) (n : Nat) (e : Env) (ts : List (Task Env)) (vs : List Out) :
    run shape k (count shape n) (visit e n::ts,vs)=(ts,walk shape k e n::vs) := by
  induction n using Nat.strongRecOn generalizing e ts vs with
  | ind n ih=>
    rw [count,walk]
    by_cases hc:shape.hasChild n=true
    · simp only [hc,dite_true]
      by_cases hb:shape.isBinary n=true
      · simp only [hb,ite_true]
        have en : 2+count shape (shape.firstCode n)+count shape (shape.secondCode n)=1+count shape (shape.firstCode n)+count shape (shape.secondCode n)+1 := by omega
        rw [en,runAdd,runAdd,runAdd,runOne,runOne]
        have hs : step shape k (visit e n::ts,vs)=
            (visit (k.first e n) (shape.firstCode n)::visit (k.second e n) (shape.secondCode n)::finish2 e n::ts,vs) := by simp [step,taskStep,visit,hc,hb]
        rw [hs]
        rw [ih _ (shape.childBound n hc).1,ih _ (shape.childBound n hc).2]
        rfl
      · have hb0 : shape.isBinary n=false:=Bool.eq_false_of_not_eq_true hb
        simp only [hb0,Bool.false_eq_true,ite_false,Nat.add_zero]
        have en : 2+count shape (shape.firstCode n)=1+count shape (shape.firstCode n)+1 := by omega
        rw [en,runAdd,runAdd,runOne,runOne]
        have hs : step shape k (visit e n::ts,vs)=(visit (k.first e n) (shape.firstCode n)::finish1 e n::ts,vs) := by simp [step,taskStep,visit,hc,hb0]
        rw [hs]
        rw [ih _ (shape.childBound n hc).1]
        rfl
    · have h:shape.hasChild n=false:=Bool.eq_false_of_not_eq_true hc
      simp [h,run,step,taskStep,visit]

theorem emptyRun (k : Kit Env Out) (n : Nat) (vs : List Out) :
    run shape k n ([],vs)=([],vs) := by induction n with |zero=>rfl |succ n ih=>rw [runEnd,ih];rfl

def execute (k : Kit Env Out) (e : Env) (n : Nat) : Out :=
  (run shape k (n+1) ([visit e n],[])).2.headD k.empty

theorem executeExact (k : Kit Env Out) (e : Env) (n : Nat) : execute shape k e n=walk shape k e n := by
  unfold execute
  rw [show n+1=count shape n+(n+1-count shape n) by have := countLe shape n; omega,runAdd,walkRun,emptyRun]
  rfl

-- The stack implementation has only total local callbacks.
variable [Primcodable Env] [Primcodable Out]
theorem headC {A : Type} [Primcodable A] (d : A) : Computable (fun l : List A=>l.headD d) :=
  ((Primrec.list_getD d).comp Primrec.id (Primrec.const 0)).to_comp.of_eq fun l=>by cases l <;> rfl

theorem taskStepComp (k : Kit Env Out) (hk : Effective k) : Computable₂ (taskStep shape k) := by
  let X := State Env Out×Task Env
  let e : Computable (fun p : X=>p.2.2.1) := Computable.fst.comp (Computable.snd.comp Computable.snd)
  let n : Computable (fun p : X=>p.2.2.2) := Computable.snd.comp (Computable.snd.comp Computable.snd)
  let tag : Computable (fun p : X=>p.2.1) := Computable.fst.comp Computable.snd
  let ts : Computable (fun p : X=>p.1.1) := Computable.fst.comp Computable.fst
  let vs : Computable (fun p : X=>p.1.2) := Computable.snd.comp Computable.fst
  let first := hk.first.comp e n
  let second := hk.second.comp e n
  let v1 : Computable (fun p : X=>visit (k.first p.2.2.1 p.2.2.2) (shape.firstCode p.2.2.2)) :=
    (Computable.const 0).pair (first.pair (shape.firstCodePrim.to_comp.comp n))
  let v2 : Computable (fun p : X=>visit (k.second p.2.2.1 p.2.2.2) (shape.secondCode p.2.2.2)) :=
    (Computable.const 0).pair (second.pair (shape.secondCodePrim.to_comp.comp n))
  let f1 : Computable (fun p : X=>finish1 p.2.2.1 p.2.2.2) := (Computable.const 1).pair (e.pair n)
  let f2 : Computable (fun p : X=>finish2 p.2.2.1 p.2.2.2) := (Computable.const 2).pair (e.pair n)
  let leaf : Computable (fun p : X=>k.finish p.2.2.1 p.2.2.2 k.empty k.empty) :=
    hk.finish.comp (e.pair (n.pair (Computable.const (k.empty,k.empty))))
  let hv := (headC k.empty).comp vs
  let vt := Primrec.list_tail.to_comp.comp vs
  let hv2 := (headC k.empty).comp vt
  let vt2 := Primrec.list_tail.to_comp.comp vt
  let r1 := hk.finish.comp (e.pair (n.pair (hv.pair (Computable.const k.empty))))
  let r2 := hk.finish.comp (e.pair (n.pair (hv2.pair hv)))
  refine Computable₂.mk ((Computable.cond ((Primrec.beq.comp Primrec.id (Primrec.const 0)).to_comp.comp tag)
    (Computable.cond (shape.childPrim.to_comp.comp n)
      (Computable.cond (shape.binaryPrim.to_comp.comp n)
        ((Computable.list_cons.comp v1 (Computable.list_cons.comp v2 (Computable.list_cons.comp f2 ts))).pair vs)
        ((Computable.list_cons.comp v1 (Computable.list_cons.comp f1 ts)).pair vs))
      (ts.pair (Computable.list_cons.comp leaf vs)))
    (Computable.cond ((Primrec.beq.comp Primrec.id (Primrec.const 1)).to_comp.comp tag)
      (ts.pair (Computable.list_cons.comp r1 vt)) (ts.pair (Computable.list_cons.comp r2 vt2)))).of_eq ?_)
  intro p
  simp [taskStep,beq_iff_eq]

theorem stepComp (k : Kit Env Out) (hk : Effective k) : Computable (step shape k) := by
  let X := State Env Out
  have h : Computable (fun p : X×(Task Env×List (Task Env))=>taskStep shape k (p.2.2,p.1.2) p.2.1) :=
    (taskStepComp shape k hk).comp (((Computable.snd.comp Computable.snd).pair (Computable.snd.comp Computable.fst))) (Computable.fst.comp Computable.snd)
  exact (Computable.option_casesOn (Computable.unconsPrim.to_comp.comp Computable.fst) Computable.id h.to₂).of_eq fun s=>by
    rcases s with ⟨ts,vs⟩
    cases ts <;> rfl

theorem executeComp (k : Kit Env Out) (hk : Effective k) : Computable₂ (execute shape k) := by
  let X := Env×Nat
  have hinit : Computable (fun p : X=>([visit p.1 p.2],([]:List Out))) :=
    (Computable.list_cons.comp ((Computable.const 0).pair (Computable.fst.pair Computable.snd)) (Computable.const [])).pair (Computable.const [])
  have h := Computable.nat_rec (Computable.succ.comp Computable.snd) hinit
    ((stepComp shape k hk).comp (Computable.snd.comp Computable.snd)).to₂
  exact Computable₂.mk ((headC k.empty).comp (Computable.snd.comp h))

theorem walkComputable (k : Kit Env Out) (hk : Effective k) : Computable₂ (walk shape k) :=
  Computable₂.mk ((executeComp shape k hk).of_eq fun p=>executeExact shape k p.1 p.2)

#print axioms executeExact
#print axioms walkComputable
end NativeQuery.NumericTreeWalk
