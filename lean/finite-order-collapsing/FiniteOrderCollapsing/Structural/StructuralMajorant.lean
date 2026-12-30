import GradedClocks.Internal.ApertureCPS

/-! Executable finite symbolic family grammar from abstract-majorant-order.md.
   No arbitrary evaluator index is accepted in a family constructor.
   Fuel is an explicit computational resource, not a logical hypothesis;
   the all-source totality and order proof is currently mathematical. -/
namespace FiniteTrace.StructuralMajorant

inductive Expr where
  | var (i : Nat)
  | lam (b : Expr)
  | app (f x : Expr)
  | draw
  deriving Repr, DecidableEq

def emit : Aperture.Pure.S → Expr
  | .var i => .var i
  | .lam b => .lam (emit b)
  | .app f x => .app (emit f) (emit x)
  | .draw => .draw

/-- Bound of the free-variable indices plus one. -/
def width : Expr → Nat
  | .var i => i+1
  | .lam b => (width b)-1
  | .app f x => max (width f) (width x)
  | .draw => 0

mutual
  inductive Value where
    | clos (body : Expr) (env : List Value)
    | num (n : Nat)
    | iter (n : Nat) (f : Value)
    | join (fam : Family)
    deriving Repr
  inductive Family where
    | allNumerals
    | applyResults (fam : Family) (x : Value)
    deriving Repr
end

inductive Cost where
  | zero
  | one
  | sum (parts : List Cost)
  | applyCosts (fam : Family) (x : Value)
  | root (e : Expr) (env : List Value)
  deriving Repr

abbrev Pair := Cost × Value

mutual
  def evaluate : Nat → Expr → List Value → Option Pair
    | 0,_,_ => none
    | fuel+1,e,env =>
      match e with
      | .var i => (env[i]?).map fun v => (.one,v)
      | .lam b => some (.one,.clos b (env.take ((width b)-1)))
      | .draw => some (.one,.join .allNumerals)
      | .app f x => do
        let (cf,vf) ← evaluate fuel f env
        let (cx,vx) ← evaluate fuel x env
        let (ca,v) ← applyValue fuel vf vx
        return (.sum [ca,.one,cx,.one,cf,.one],v)
  def applyValue : Nat → Value → Value → Option Pair
    | 0,_,_ => none
    | fuel+1,v,x =>
      match v with
      | .clos b env => do
        let (cb,w) ← evaluate fuel b (x::env)
        return (.sum [cb,.one],w)
      | .num n => some (.one,.iter n x)
      | .iter n f => do
        let (parts,w) ← (List.range n).foldlM
          (fun (prev : List Cost × Value) _ => do
            let (c,y) ← applyValue fuel f prev.2
            return (c :: .one :: prev.1,y))
          ([],x)
        return (.sum (.one :: parts ++ [.one]),w)
      | .join h => some (.sum [.applyCosts h x,.one],.join (.applyResults h x))
  def member : Nat → Family → Nat → Option Value
    | 0,_,_ => none
    | fuel+1,fam,n =>
      match fam with
      | .allNumerals => some (.num n)
      | .applyResults h x => do
        let f ← member fuel h n
        return (← applyValue fuel f x).2
end

def child (fuel : Nat) (c : Cost) (i : Nat) : Option Cost :=
  match c with
  | .zero | .one => none
  | .sum l => l[i]?
  | .applyCosts h x => do
    let f ← member fuel h i
    return (← applyValue fuel f x).1
  | .root e env =>
    if i = 0 then (evaluate fuel e env).map Prod.fst else none

def legal (fuel : Nat) (c : Cost) : List Nat → Bool
  | [] => match c with | .one => true | _ => false
  | i::p => match child fuel c i with
    | none => false
    | some c' => legal fuel c' p

def pathCmp : List Nat → List Nat → Ordering
  | [],[] => .eq
  | [],_::_ => .lt
  | _::_,[] => .gt
  | a::p,b::q => match compare a b with
    | .eq => pathCmp p q
    | .lt => .lt
    | .gt => .gt

def comparePos (fuel : Nat) (c : Cost) (p q : List Nat) : Option Ordering :=
  if legal fuel c p && legal fuel c q then some (pathCmp p q) else none

/-- The assignment itself is a finite syntax constructor; no source run or
typed evaluator is called in order to construct the root order. -/
def assign (m : Aperture.Pure.S) : Cost := .root (emit m) []

theorem noAncestor (fuel : Nat) (c : Cost) (p q : List Nat)
    (h : legal fuel c p = true) (hq : legal fuel c (p ++ q) = true) : q = [] := by
  induction p generalizing c with
  | nil =>
    cases c <;> simp [legal] at h
    cases q with
    | nil => rfl
    | cons i rest => simp [legal,child] at hq
  | cons i p ih =>
    simp only [legal] at h
    cases e : child fuel c i with
    | none => simp [e] at h
    | some d =>
      simp only [e] at h
      simp only [List.cons_append,legal,e] at hq
      exact ih d h hq

end FiniteTrace.StructuralMajorant

namespace FiniteTrace.StructuralMajorant

/-- Explicit symbolic interpreter tasks.  Each transition is a bounded
    manipulation of finite constructor codes: it performs no abstract
    recursive evaluation in one step. -/
inductive Task where
  | eval (e : Expr) (env : List Value)
  | app (f x : Value)
  | select (h : Family) (n : Nat)
  | pair (c : Cost) (v : Value)
  | val (v : Value)

inductive Frame where
  | awaitFun (x : Expr) (env : List Value)
  | awaitArg (cf : Cost) (f : Value)
  | awaitCall (cf cx : Cost)
  | awaitBody
  | awaitIter (remaining : Nat) (f : Value) (parts : List Cost)
  | awaitMember (x : Value)
  | awaitResult
  | awaitCost (x : Value)

structure Machine where
  task : Task
  stack : List Frame

def continueIter (n : Nat) (f x : Value) (parts : List Cost) (k : List Frame) : Machine :=
  match n with
  | 0 => ⟨.pair (.sum (.one :: parts ++ [.one])) x,k⟩
  | n+1 => ⟨.app f x,.awaitIter n f parts :: k⟩

/-- No loops inside step other than bounded syntax/list manipulation. -/
def step (m : Machine) : Option Machine :=
  match m.task,m.stack with
  | .eval (.var i) env,k => (env[i]?).map fun v => ⟨.pair .one v,k⟩
  | .eval (.lam b) env,k => some ⟨.pair .one (.clos b (env.take ((width b)-1))),k⟩
  | .eval .draw _,k => some ⟨.pair .one (.join .allNumerals),k⟩
  | .eval (.app f x) env,k => some ⟨.eval f env,.awaitFun x env :: k⟩
  | .app (.clos b env) x,k => some ⟨.eval b (x::env),.awaitBody :: k⟩
  | .app (.num n) x,k => some ⟨.pair .one (.iter n x),k⟩
  | .app (.iter n f) x,k => some (continueIter n f x [] k)
  | .app (.join h) x,k => some ⟨.pair (.sum [.applyCosts h x,.one]) (.join (.applyResults h x)),k⟩
  | .select .allNumerals n,k => some ⟨.val (.num n),k⟩
  | .select (.applyResults h x) n,k => some ⟨.select h n,.awaitMember x :: k⟩
  | .pair cf f,.awaitFun x env :: k => some ⟨.eval x env,.awaitArg cf f :: k⟩
  | .pair cx x,.awaitArg cf f :: k => some ⟨.app f x,.awaitCall cf cx :: k⟩
  | .pair ca y,.awaitCall cf cx :: k => some ⟨.pair (.sum [ca,.one,cx,.one,cf,.one]) y,k⟩
  | .pair cb y,.awaitBody :: k => some ⟨.pair (.sum [cb,.one]) y,k⟩
  | .pair c y,.awaitIter n f parts :: k => some (continueIter n f y (c :: .one :: parts) k)
  | .val f,.awaitMember x :: k => some ⟨.app f x,.awaitResult :: k⟩
  | .val f,.awaitCost x :: k => some ⟨.app f x,k⟩
  | .pair _ y,.awaitResult :: k => some ⟨.val y,k⟩
  | _,_ => none

def runSteps : Nat → Machine → Option Machine
  | 0,m => some m
  | n+1,m => (step m).bind (runSteps n)

def resultCost (m : Machine) : Option Cost :=
  match m.task,m.stack with
  | .pair c _,[] => some c
  | _,_ => none

theorem stopCost {m : Machine} {c : Cost} (h : resultCost m = some c) :
    step m = none := by
  cases m with
  | mk t k =>
    cases t <;> cases k <;> simp_all [resultCost,step]

/-- Deterministic first-halt cost certificate: a bounded number of explicit
    transition steps, not a depth bound on recursive function normalization. -/
def certifiedCost (steps : Nat) (m : Machine) : Option Cost :=
  (runSteps steps m).bind resultCost

theorem runStepsFrozen {n : Nat} {m m' : Machine} (hn : runSteps n m = some m')
    (h : step m' = none) (pos : 0 < d) :
    runSteps (n+d) m = none := by
  induction n generalizing m with
  | zero =>
    simp [runSteps] at hn
    subst m'
    cases d <;> simp_all [runSteps]
  | succ n ih =>
    rw [Nat.succ_add,runSteps]
    cases e : step m with
    | none => simp [runSteps,e] at hn
    | some a =>
      simp only [runSteps,e,Option.bind_some] at hn
      simpa only [e,Option.bind_some] using ih hn

theorem certificateUnique {m : Machine} {a b : Nat} {c c' : Cost}
    (h : certifiedCost a m = some c) (h' : certifiedCost b m = some c') :
    a = b := by
  have noLater {n k : Nat} (hp : n < k) (s : certifiedCost n m = some c)
      (t : certifiedCost k m = some c') : False := by
    unfold certifiedCost at s t
    cases e : runSteps n m with
    | none => simp [e] at s
    | some m' =>
      simp only [e,Option.bind_some] at s
      have hz := runStepsFrozen e (stopCost s) (Nat.sub_pos_of_lt hp)
      rw [Nat.add_sub_of_le (Nat.le_of_lt hp)] at hz
      simp [hz] at t
  rcases Nat.lt_trichotomy a b with hab | heq | hba
  · exact False.elim (noLater hab h h')
  · exact heq
  · have ng : certifiedCost a m = some c := h
    unfold certifiedCost at h' h
    cases e : runSteps b m with
    | none => simp [e] at h'
    | some m' =>
      simp only [e,Option.bind_some] at h'
      have hz := runStepsFrozen e (stopCost h') (Nat.sub_pos_of_lt hba)
      rw [Nat.add_sub_of_le (Nat.le_of_lt hba)] at hz
      simp [hz] at h

/-- Check a finite path of (summand index, exact first-halt step count)
    certificates. At a finite sum the count is required to be zero. -/
def certifiedChild (c : Cost) (i steps : Nat) : Option Cost :=
  match c with
  | .zero | .one => none
  | .sum l => if steps = 0 then l[i]? else none
  | .applyCosts h x => certifiedCost steps ⟨.select h i,[.awaitCost x]⟩
  | .root e env =>
    if i = 0 then certifiedCost steps ⟨.eval e env,[]⟩ else none

def checked : Cost → List (Nat × Nat) → Bool
  | c,[] => match c with | .one => true | _ => false
  | c,(i,t)::p => match certifiedChild c i t with
    | none => false
    | some d => checked d p
termination_by _ p => p.length

def compareChecked (c : Cost) (p q : List (Nat × Nat)) : Option Ordering :=
  if checked c p && checked c q then
    some (pathCmp (p.map Prod.fst) (q.map Prod.fst))
  else none

theorem childCertificateUnique {c : Cost} {i a b : Nat} {d d' : Cost}
    (h : certifiedChild c i a = some d) (h' : certifiedChild c i b = some d') : a=b := by
  cases c <;> simp only [certifiedChild] at h h'
  · contradiction
  · contradiction
  · split at h <;> split at h' <;> simp_all
  · exact certificateUnique h h'
  · split at h <;> split at h' <;> simp_all
    exact certificateUnique h h'

/-- Unique legal path certificate: equality of index paths entails equality
    of all first-halt budgets, so the presentation is not a preorder with
    many copies of the same position. -/
theorem checkedUnique (c : Cost) (p q : List (Nat × Nat))
    (hp : checked c p = true) (hq : checked c q = true)
    (heq : p.map Prod.fst = q.map Prod.fst) : p=q := by
  induction p generalizing c q with
  | nil => cases q <;> simp_all
  | cons a p ih =>
    cases q with
    | nil => simp at heq
    | cons b q =>
      rcases a with ⟨i,s⟩
      rcases b with ⟨j,t⟩
      simp only [List.map_cons,List.cons.injEq] at heq
      obtain ⟨e,er⟩ := heq
      subst j
      simp only [checked] at hp hq
      cases cu : certifiedChild c i s with
      | none => simp [cu] at hp
      | some d =>
        cases v : certifiedChild c i t with
        | none => simp [v] at hq
        | some d' =>
          have et := childCertificateUnique cu v
          subst t
          have ed : d=d' := Option.some.inj (cu.symm.trans v)
          subst d'
          simp only [cu] at hp hq
          exact congrArg (List.cons (i,s)) (ih d q hp hq er)

#print axioms noAncestor
#print axioms certificateUnique
#print axioms checkedUnique
end FiniteTrace.StructuralMajorant

namespace FiniteTrace.StructuralMajorant

theorem pathCmpEq (p q : List Nat) : pathCmp p q = .eq ↔ p=q := by
  induction p generalizing q with
  | nil => cases q <;> simp [pathCmp]
  | cons i p ih =>
    cases q with
    | nil => simp [pathCmp]
    | cons j q =>
      simp only [pathCmp,List.cons.injEq]
      cases e : compare i j with
      | lt =>
        have hne : i ≠ j := by intro h; subst j; simp at e
        simp [hne]
      | gt =>
        have hne : i ≠ j := by intro h; subst j; simp at e
        simp [hne]
      | eq =>
        have h : i=j := by simpa using e
        subst j
        simpa using ih q

theorem compareCheckedEq {c : Cost} {p q : List (Nat × Nat)}
    (hp : checked c p = true) (hq : checked c q = true) :
    compareChecked c p q = some .eq ↔ p=q := by
  simp only [compareChecked,hp,hq,Bool.and_self,ite_true,Option.some.injEq,pathCmpEq]
  exact ⟨checkedUnique c p q hp hq,fun e => congrArg (List.map Prod.fst) e⟩

def findSteps (cap : Nat) (m : Machine) : Option (Nat × Cost) :=
  match resultCost m with
  | some c => some (0,c)
  | none => match cap with
    | 0 => none
    | n+1 => do
      let m' ← step m
      let (k,c) ← findSteps n m'
      return (k+1,c)

#print axioms compareCheckedEq
end FiniteTrace.StructuralMajorant

namespace FiniteTrace.StructuralMajorant
inductive Reach : Machine → Machine → Prop where
  | refl (m) : Reach m m
  | next {m q r} : step m = some q → Reach q r → Reach m r

theorem Reach.trans {m q r} (a : Reach m q) (b : Reach q r) : Reach m r := by
  induction a with
  | refl => exact b
  | next h _ ih => exact .next h (ih b)

theorem Reach.hasSteps {m q} (h : Reach m q) : ∃ n, runSteps n m = some q := by
  induction h with
  | refl => exact ⟨0,rfl⟩
  | next hv _ ih =>
    obtain ⟨n,hn⟩ := ih
    exact ⟨n+1,by simp [runSteps,hv,hn]⟩

def EComplete (fuel : Nat) :=
  ∀ e env c w, evaluate fuel e env = some (c,w) →
    ∀ k, Reach ⟨.eval e env,k⟩ ⟨.pair c w,k⟩
def AComplete (fuel : Nat) :=
  ∀ f x c w, applyValue fuel f x = some (c,w) →
    ∀ k, Reach ⟨.app f x,k⟩ ⟨.pair c w,k⟩
def MComplete (fuel : Nat) :=
  ∀ h n w, member fuel h n = some w →
    ∀ k, Reach ⟨.select h n,k⟩ ⟨.val w,k⟩

theorem iterList (fuel : Nat) (hc : AComplete fuel) (l : List Nat)
    (f x : Value) (parts parts' : List Cost) (w : Value)
    (h : l.foldlM (fun (prev : List Cost × Value) _ => do
          let (c,y) ← applyValue fuel f prev.2
          return (c :: .one :: prev.1,y)) (parts,x) = some (parts',w))
    (k : List Frame) :
    Reach (continueIter l.length f x parts k) ⟨.pair (.sum (.one :: parts' ++ [.one])) w,k⟩ := by
  induction l generalizing x parts with
  | nil =>
    simp at h
    rcases h with ⟨rfl,rfl⟩
    exact .refl _
  | cons i l ih =>
    simp only [List.foldlM_cons] at h
    cases e : applyValue fuel f x with
    | none => simp [e] at h
    | some p =>
      rcases p with ⟨c,y⟩
      simp only [e] at h
      have q := hc f x c y e (.awaitIter l.length f parts :: k)
      apply Reach.trans q
      apply Reach.next rfl
      exact ih y (c :: .one :: parts) h

theorem machineComplete (fuel : Nat) : EComplete fuel ∧ AComplete fuel ∧ MComplete fuel := by
  induction fuel with
  | zero => simp [EComplete,AComplete,MComplete,evaluate,applyValue,member]
  | succ fuel ih =>
    obtain ⟨ie,ia,im⟩ := ih
    refine ⟨?_,?_,?_⟩
    · intro e env c w ok k
      cases e with
      | var i =>
        simp only [evaluate] at ok
        cases ev : env[i]? with
        | none => simp [ev] at ok
        | some x =>
          simp [ev] at ok
          obtain ⟨rfl,rfl⟩ := ok
          exact .next (by simp [step,ev]) (.refl _)
      | lam b =>
        simp [evaluate] at ok
        obtain ⟨rfl,rfl⟩ := ok
        exact .next rfl (.refl _)
      | draw =>
        simp [evaluate] at ok
        obtain ⟨rfl,rfl⟩ := ok
        exact .next rfl (.refl _)
      | app f x =>
        simp only [evaluate] at ok
        cases ef : evaluate fuel f env with
        | none => simp [ef] at ok
        | some p =>
          rcases p with ⟨cf,vf⟩
          cases ex : evaluate fuel x env with
          | none => simp [ef,ex] at ok
          | some p =>
            rcases p with ⟨cx,vx⟩
            cases ea : applyValue fuel vf vx with
            | none => simp [ef,ex,ea] at ok
            | some p =>
              rcases p with ⟨ca,w'⟩
              simp [ef,ex,ea] at ok
              obtain ⟨rfl,rfl⟩ := ok
              refine .next rfl (Reach.trans (ie _ _ _ _ ef _) (.next rfl ?_))
              refine Reach.trans (ie _ _ _ _ ex _) (.next rfl ?_)
              exact Reach.trans (ia _ _ _ _ ea _) (.next rfl (.refl _))
    · intro f x c w ok k
      cases f with
      | clos b env =>
        simp only [applyValue] at ok
        cases eb : evaluate fuel b (x::env) with
        | none => simp [eb] at ok
        | some p =>
          rcases p with ⟨cb,y⟩
          simp [eb] at ok
          obtain ⟨rfl,rfl⟩ := ok
          exact .next rfl (Reach.trans (ie _ _ _ _ eb _) (.next rfl (.refl _)))
      | num n =>
        simp [applyValue] at ok
        obtain ⟨rfl,rfl⟩ := ok
        exact .next rfl (.refl _)
      | join fam =>
        simp [applyValue] at ok
        obtain ⟨rfl,rfl⟩ := ok
        exact .next rfl (.refl _)
      | iter n f =>
        simp only [applyValue] at ok
        cases e : (List.range n).foldlM
            (fun (prev : List Cost × Value) _ =>
                (applyValue fuel f prev.2).bind fun p =>
                  some (p.1 :: .one :: prev.1,p.2)) ([],x) with
        | none => simp [e] at ok
        | some p =>
          rcases p with ⟨parts,y⟩
          simp [e] at ok
          obtain ⟨rfl,rfl⟩ := ok
          apply Reach.next rfl
          simpa using iterList fuel ia (List.range n) f x [] parts y e k
    · intro h n w ok k
      cases h with
      | allNumerals =>
        simp [member] at ok
        subst w
        exact .next rfl (.refl _)
      | applyResults fam x =>
        simp only [member] at ok
        cases eh : member fuel fam n with
        | none => simp [eh] at ok
        | some f =>
          cases ea : applyValue fuel f x with
          | none => simp [eh,ea] at ok
          | some p =>
            rcases p with ⟨c,y⟩
            simp [eh,ea] at ok
            subst w
            exact .next rfl (Reach.trans (im _ _ _ eh _) (.next rfl
              (Reach.trans (ia _ _ _ _ ea _) (.next rfl (.refl _)))))

theorem compiledCostCertificate {fuel : Nat} {e : Expr} {env : List Value}
    {c : Cost} {v : Value} (h : evaluate fuel e env = some (c,v)) :
    ∃ steps, certifiedCost steps ⟨.eval e env,[]⟩ = some c := by
  obtain ⟨n,hn⟩ := Reach.hasSteps ((machineComplete fuel).1 _ _ _ _ h [])
  exact ⟨n,by simp [certifiedCost,hn,resultCost]⟩

#print axioms machineComplete
#print axioms compiledCostCertificate
end FiniteTrace.StructuralMajorant

