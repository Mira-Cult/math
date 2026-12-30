import FiniteOrderCollapsing.Lazy.LazyCapture
namespace FiniteTrace.LazyMajorant
open StructuralMajorant

inductive ExprD where
  | head (v : Value)
  | eval (e : Expr) (env : List Value)
  | apply (f x : ExprD)
  | invoke (f x : Value)
  | iter (n : Nat) (f : Value) (x : ExprD)
  | member (h : Family) (n : Nat)
inductive Frame where
  | awaitF (x : ExprD)
  | awaitX (f : Value)
structure Machine where
  task : ExprD
  stack : List Frame

def step : Machine → Option Machine
  | ⟨.head _,[]⟩ => none
  | ⟨.head f,.awaitF x::k⟩ => some ⟨x,.awaitX f::k⟩
  | ⟨.head x,.awaitX f::k⟩ => some ⟨.invoke f x,k⟩
  | ⟨.eval (.var i) env,k⟩ => (env[i]?).map fun v => ⟨.head v,k⟩
  | ⟨.eval (.lam b) env,k⟩ => some ⟨.head (.clos b (env.take (width b-1))),k⟩
  | ⟨.eval .draw _,k⟩ => some ⟨.head (.join .allNumerals),k⟩
  | ⟨.eval (.app f x) env,k⟩ => some ⟨.apply (.eval f env) (.eval x env),k⟩
  | ⟨.apply f x,k⟩ => some ⟨f,.awaitF x::k⟩
  | ⟨.invoke (.clos b env) x,k⟩ => some ⟨.eval b (x::env),k⟩
  | ⟨.invoke (.num n) x,k⟩ => some ⟨.head (.iter n x),k⟩
  | ⟨.invoke (.iter n f) x,k⟩ => some ⟨.iter n f (.head x),k⟩
  | ⟨.invoke (.join h) x,k⟩ => some ⟨.head (.join (.applyResults h x)),k⟩
  | ⟨.iter 0 _ x,k⟩ => some ⟨x,k⟩
  | ⟨.iter (n+1) f x,k⟩ => some ⟨.apply (.head f) (.iter n f x),k⟩
  | ⟨.member .allNumerals n,k⟩ => some ⟨.head (.num n),k⟩
  | ⟨.member (.applyResults h x) n,k⟩ => some ⟨.apply (.member h n) (.head x),k⟩

def run : Nat → Machine → Option Machine
  | 0,m => some m
  | n+1,m => (step m).bind (run n)

def appendStack (m : Machine) (k : List Frame) : Machine :=
  ⟨m.task,m.stack ++ k⟩

theorem stepLift {m m' : Machine} (h : step m = some m') (k : List Frame) :
    step (appendStack m k) = some (appendStack m' k) := by
  rcases m with ⟨d,s⟩
  cases d with
  | head v =>
    cases s with
    | nil => simp [step] at h
    | cons f fs =>
      cases f <;> simp only [step,Option.some.injEq] at h <;> subst m' <;> rfl
  | eval e env =>
    cases e with
    | var i =>
      cases a : env[i]? with
      | none => simp [step,a] at h
      | some v =>
        simp only [step,a,Option.map_some,Option.some.injEq] at h
        subst m'
        simp [appendStack,step,a]
    | lam _ | app _ _ | draw =>
      simp only [step,Option.some.injEq] at h
      subst m'
      rfl
  | apply f x => simp only [step,Option.some.injEq] at h; subst m'; rfl
  | invoke f x =>
    cases f <;> simp only [step,Option.some.injEq] at h <;> subst m' <;> rfl
  | iter n f x =>
    cases n <;> simp only [step,Option.some.injEq] at h <;> subst m' <;> rfl
  | member fam n =>
    cases fam <;> simp only [step,Option.some.injEq] at h <;> subst m' <;> rfl

def result (m : Machine) : Option Value :=
  match m with | ⟨.head v,[]⟩ => some v | _ => none

def verify (n : Nat) (d : ExprD) : Option Value := (run n ⟨d,[]⟩).bind result

theorem stop {m : Machine} (h : result m = some v) :
    step m = none := by
  rcases m with ⟨d,k⟩
  cases d <;> cases k <;> simp_all [result,step]

theorem runPlus (n l : Nat) (m : Machine) :
    run (n+l) m = (run n m).bind (run l) := by
  induction n generalizing m with
  | zero => simp [run]
  | succ n ih =>
    rw [Nat.succ_add,run,run]
    cases step m <;> simp [ih]

theorem runLift {n : Nat} {m m' : Machine} (h : run n m = some m') (k : List Frame) :
    run n (appendStack m k) = some (appendStack m' k) := by
  induction n generalizing m with
  | zero => simp [run] at h; subst m'; rfl
  | succ n ih =>
    cases e : step m with
    | none => simp [run,e] at h
    | some a =>
      simp only [run,e,Option.bind_some] at h
      simp only [run,stepLift e k,Option.bind_some]
      exact ih h

theorem verifyRun {n : Nat} {d : ExprD} {v : Value} (h : verify n d = some v) :
    run n ⟨d,[]⟩ = some ⟨.head v,[]⟩ := by
  unfold verify at h
  cases e : run n ⟨d,[]⟩ with
  | none => simp [e] at h
  | some m =>
    rcases m with ⟨d',k⟩
    cases d' <;> cases k <;> simp_all [result]

theorem runVerify {n : Nat} {d : ExprD} {v : Value}
    (h : run n ⟨d,[]⟩ = some ⟨.head v,[]⟩) : verify n d = some v := by
  simp [verify,h,result]

theorem firstHeadUnique {d : ExprD} {a b : Nat} {v w : Value}
    (h : verify a d = some v) (g : verify b d = some w) : a = b ∧ v = w := by
  have ha := verifyRun h
  have hb := verifyRun g
  have impossible (n l : Nat) (x y : Value)
      ( hn : run n ⟨d,[]⟩ = some ⟨.head x,[]⟩)
      (hl : run (n+l+1) ⟨d,[]⟩ = some ⟨.head y,[]⟩) : False := by
    rw [Nat.add_assoc,runPlus,hn] at hl
    simp [run,step] at hl
  rcases Nat.lt_trichotomy a b with hlt | heq | hgt
  · exact False.elim (impossible a (b-a-1) v w ha (by rw [show a+(b-a-1)+1=b by omega]; exact hb))
  · subst b
    rw [h] at g
    exact ⟨rfl,Option.some.inj g⟩
  · exact False.elim (impossible b (a-b-1) w v hb (by rw [show b+(a-b-1)+1=a by omega]; exact ha))
/-- Composing two operand receipts with the actual invocation receipt. -/
theorem applyReceipt {f x : ExprD} {fv xv yv : Value} {a b c : Nat}
    (hf : verify a f = some fv) (hx : verify b x = some xv)
    (hc : verify c (.invoke fv xv) = some yv) :
    verify (1+a+1+b+1+c) (.apply f x) = some yv := by
  apply runVerify
  have fa := runLift (verifyRun hf) [Frame.awaitF x]
  have xa := runLift (verifyRun hx) [Frame.awaitX fv]
  have ca := verifyRun hc
  simp only [appendStack,List.nil_append] at fa xa
  rw [show 1+a+1+b+1+c=1+(a+(1+(b+(1+c)))) by omega]
  simp only [runPlus,run,step,Option.bind_some]
  rw [fa]
  simp only [Option.bind_some,runPlus,run,step]
  rw [xa]
  simp only [Option.bind_some]
  rw [runPlus]
  simpa [run,step] using ca

theorem prependReceipt {d d' : ExprD} {n : Nat} {v : Value}
    (s : step ⟨d,[]⟩ = some ⟨d',[]⟩) (h : verify n d' = some v) :
    verify (n+1) d = some v := by
  apply runVerify
  simp only [run,s,Option.bind_some]
  exact verifyRun h

theorem memberReceipt {h : Family} {n a c : Nat} {fv xv yv : Value}
    (hm : verify a (.member h n) = some fv)
    (hc : verify c (.invoke fv xv) = some yv) :
    verify (a+c+4) (.member (.applyResults h xv) n) = some yv := by
  have r := prependReceipt (d := .member (.applyResults h xv) n)
    (d' := .apply (.member h n) (.head xv)) rfl
    (applyReceipt hm (show verify 0 (.head xv) = some xv from rfl) hc)
  simpa only [show 1+a+1+0+1+c+1=a+c+4 by omega] using r

theorem iterReceipt {n a c : Nat} {fv xv yv zv : Value}
    (hi : verify a (.iter n fv (.head xv)) = some yv)
    (hc : verify c (.invoke fv yv) = some zv) :
    verify (a+c+4) (.iter (n+1) fv (.head xv)) = some zv := by
  have r := prependReceipt (d := .iter (n+1) fv (.head xv))
    (d' := .apply (.head fv) (.iter n fv (.head xv))) rfl
    (applyReceipt (show verify 0 (.head fv) = some fv from rfl) hi hc)
  simpa only [show 1+0+1+a+1+c+1=a+c+4 by omega] using r

#print axioms firstHeadUnique
#print axioms applyReceipt
#print axioms prependReceipt
#print axioms memberReceipt
#print axioms iterReceipt

def EvalOK (fuel : Nat) : Prop :=
  ∀ e env c v, evaluate fuel e env = some (c,v) →
    ∃ n, verify n (.eval e env) = some v

def ApplyOK (fuel : Nat) : Prop :=
  ∀ f x c v, applyValue fuel f x = some (c,v) →
    ∃ n, verify n (.invoke f x) = some v

def MemberOK (fuel : Nat) : Prop :=
  ∀ h i v, member fuel h i = some v →
    ∃ n, verify n (.member h i) = some v

def foldOne (fuel : Nat) (f : Value) (prev : List Cost × Value) (_ : Nat) :
    Option (List Cost × Value) := do
  let (c,y) ← applyValue fuel f prev.2
  return (c :: .one :: prev.1,y)

theorem iterFoldReceipt {fuel : Nat} (aok : ApplyOK fuel)
    {f x : Value} {n : Nat} {parts : List Cost} {v : Value}
    (h : (List.range n).foldlM (foldOne fuel f) ([],x) = some (parts,v)) :
    ∃ a, verify a (.iter n f (.head x)) = some v := by
  induction n generalizing parts v with
  | zero =>
    simp at h
    obtain ⟨_,rfl⟩ := h
    exact ⟨1,rfl⟩
  | succ n ih =>
    rw [List.range_succ,List.foldlM_append] at h
    simp only [List.foldlM_cons,List.foldlM_nil] at h
    change (((List.range n).foldlM (foldOne fuel f) ([],x)).bind fun p => (foldOne fuel f p n).bind some) = some (parts,v) at h
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨⟨ps,uv⟩,hh,p,hp,hs⟩ := h
    cases hs
    have hs := hp
    obtain ⟨a,ha⟩ := ih hh
    change ((applyValue fuel f uv).bind fun r => some (r.1 :: .one :: ps,r.2)) = some (parts,v) at hs
    simp only [Option.bind_eq_some_iff] at hs
    obtain ⟨⟨c,w⟩,hc,hw⟩ := hs
    simp at hw
    obtain ⟨_,rfl⟩ := hw
    obtain ⟨b,hb⟩ := aok f uv c w hc
    exact ⟨a+b+4,iterReceipt ha hb⟩

theorem eagerReceipts (fuel : Nat) : EvalOK fuel ∧ ApplyOK fuel ∧ MemberOK fuel := by
  induction fuel with
  | zero => simp [EvalOK,ApplyOK,MemberOK,evaluate,applyValue,member]
  | succ fuel ih =>
    obtain ⟨ev,ap,me⟩ := ih
    refine ⟨?_,?_,?_⟩
    · intro e env c v h
      cases e with
      | var i =>
        simp only [evaluate,Option.map_eq_some_iff] at h
        obtain ⟨w,hw,hw'⟩ := h
        cases hw'
        exact ⟨1,by simp [verify,run,step,hw,result]⟩
      | lam b =>
        simp only [evaluate,Option.some.injEq,Prod.mk.injEq] at h
        obtain ⟨_,rfl⟩ := h
        exact ⟨1,rfl⟩
      | draw =>
        simp only [evaluate,Option.some.injEq,Prod.mk.injEq] at h
        obtain ⟨_,rfl⟩ := h
        exact ⟨1,rfl⟩
      | app f x =>
        change ((evaluate fuel f env).bind fun cf => (evaluate fuel x env).bind fun cx => (applyValue fuel cf.2 cx.2).bind fun ca => some (.sum [ca.1,.one,cx.1,.one,cf.1,.one],ca.2)) = some (c,v) at h
        simp only [Option.bind_eq_some_iff] at h
        obtain ⟨⟨cf,fv⟩,hf,⟨cx,xv⟩,hx,⟨ca,av⟩,hc,hr⟩ := h
        simp at hr
        obtain ⟨_,rfl⟩ := hr
        obtain ⟨a,ha⟩ := ev f env cf fv hf
        obtain ⟨b,hb⟩ := ev x env cx xv hx
        obtain ⟨d,hd⟩ := ap fv xv ca av hc
        exact ⟨1+a+1+b+1+d+1,prependReceipt rfl (applyReceipt ha hb hd)⟩
    · intro f x c v h
      cases f with
      | clos b env =>
        change ((evaluate fuel b (x::env)).bind fun cb => some (.sum [cb.1,.one], cb.2)) = some (c,v) at h
        simp only [Option.bind_eq_some_iff] at h
        obtain ⟨⟨cb,w⟩,hw,hr⟩ := h
        simp at hr
        obtain ⟨_,rfl⟩ := hr
        obtain ⟨a,ha⟩ := ev b (x::env) cb w hw
        exact ⟨a+1,prependReceipt rfl ha⟩
      | num n =>
        simp only [applyValue,Option.some.injEq,Prod.mk.injEq] at h
        obtain ⟨_,rfl⟩ := h
        exact ⟨1,rfl⟩
      | join h' =>
        simp only [applyValue,Option.some.injEq,Prod.mk.injEq] at h
        obtain ⟨_,rfl⟩ := h
        exact ⟨1,rfl⟩
      | iter n f =>
        change (((List.range n).foldlM (foldOne fuel f) ([],x)).bind fun p => some (.sum (.one :: p.1 ++ [.one]),p.2)) = some (c,v) at h
        simp only [Option.bind_eq_some_iff] at h
        obtain ⟨⟨ps,w⟩,hw,hr⟩ := h
        simp at hr
        obtain ⟨_,rfl⟩ := hr
        obtain ⟨a,ha⟩ := iterFoldReceipt ap (show (List.range n).foldlM (foldOne fuel f) ([],x) = some (ps,w) from hw)
        exact ⟨a+1,prependReceipt rfl ha⟩
    · intro h i v hh
      cases h with
      | allNumerals =>
        simp only [member,Option.some.injEq] at hh
        subst v
        exact ⟨1,rfl⟩
      | applyResults h x =>
        change ((member fuel h i).bind fun fv => (applyValue fuel fv x).bind fun p => some p.2) = some v at hh
        simp only [Option.bind_eq_some_iff] at hh
        obtain ⟨fv,hf,⟨c,w⟩,hc,hr⟩ := hh
        simp at hr
        subst w
        obtain ⟨a,ha⟩ := me h i fv hf
        obtain ⟨b,hb⟩ := ap fv x c v hc
        exact ⟨a+b+4,memberReceipt ha hb⟩

theorem evalSoundOnEager {fuel n : Nat} {e : Expr} {env : List Value} {c : Cost} {v w : Value}
    (he : evaluate fuel e env = some (c,v)) (hl : verify n (.eval e env) = some w) :
    v = w := by
  obtain ⟨m,hm⟩ := (eagerReceipts fuel).1 e env c v he
  exact (firstHeadUnique hm hl).2

theorem applySoundOnEager {fuel n : Nat} {f x : Value} {c : Cost} {v w : Value}
    (he : applyValue fuel f x = some (c,v)) (hl : verify n (.invoke f x) = some w) :
    v = w := by
  obtain ⟨m,hm⟩ := (eagerReceipts fuel).2.1 f x c v he
  exact (firstHeadUnique hm hl).2

theorem memberSoundOnEager {fuel n i : Nat} {h : Family} {v w : Value}
    (he : member fuel h i = some v) (hl : verify n (.member h i) = some w) :
    v = w := by
  obtain ⟨m,hm⟩ := (eagerReceipts fuel).2.2 h i v he
  exact (firstHeadUnique hm hl).2

#print axioms eagerReceipts
#print axioms evalSoundOnEager
#print axioms applySoundOnEager
#print axioms memberSoundOnEager

/-- A suspended cost uses the same tags as the eager reverse sums, but
    no eager evaluation is required to open a cost of a source expression.
    Only a call needs the two supplied head receipts. -/
inductive CostD where
  | one
  | root (e : Expr)
  | eval (e : Expr) (env : List Value)
  | call (f x : ExprD)
  | family (h : Family) (x : Value)

structure Receipt where
  left : Nat
  right : Nat
  deriving Repr, DecidableEq

def emptyReceipt : Receipt := ⟨0,0⟩

def Receipt.empty (r : Receipt) : Bool := decide (r = emptyReceipt)

def heads (r : Receipt) (f x : ExprD) : Option (Value × Value) := do
  let fv ← verify r.left f
  let xv ← verify r.right x
  return (fv,xv)

/-- Fixed-index arithmetic for reversed iteration; in particular no
    loop over the number of future applications. -/
def iteratorChild (n : Nat) (f x : Value) (i : Nat) : Option CostD :=
  if i < 2*n+2 then
    if i = 0 ∨ i = 2*n+1 ∨ i % 2 = 0 then some .one
    else some (.call (.head f) (.iter (n-(i+1)/2) f (.head x)))
  else none

def callChild (f x : Value) (i : Nat) : Option CostD :=
  match f with
  | .clos b env => if i=0 then some (.eval b (x::env))
                   else if i=1 then some .one else none
  | .num _ => none
  | .iter n f => iteratorChild n f x i
  | .join h => if i=0 then some (.family h x)
               else if i=1 then some .one else none

def next (c : CostD) (i : Nat) (r : Receipt) : Option CostD :=
  match c with
  | .call f x => do
    let (fv,xv) ← heads r f x
    callChild fv xv i
  | _ => if !r.empty then none else
    match c with
    | .one => none
    | .root e => if i=0 then some .one else if i=1 then some (.eval e []) else none
    | .eval (.app f x) env =>
      match i with
      | 0 => some (.call (.eval f env) (.eval x env))
      | 1 => some .one
      | 2 => some (.eval x env)
      | 3 => some .one
      | 4 => some (.eval f env)
      | 5 => some .one
      | _ => none
    | .eval _ _ => none
    | .family h x => some (.call (.member h i) (.head x))
    | .call _ _ => none

def leaf (c : CostD) (r : Receipt) : Bool :=
  match c with
  | .one => r.empty
  | .eval (.app _ _) _ => false
  | .eval _ _ => r.empty
  | .call f x =>
    match heads r f x with
    | some (.num _,_) => true
    | _ => false
  | _ => false

abbrev Position := List (Nat × Receipt) × Receipt

def check (c : CostD) (p : List (Nat × Receipt)) (last : Receipt) : Bool :=
  match p with
  | [] => leaf c last
  | (i,r)::p => match next c i r with
    | some d => check d p last
    | none => false

def tags (p : Position) : List Nat := p.1.map Prod.fst

def comparePosition (p q : Position) : Ordering := pathCmp (tags p) (tags q)

theorem iteratorStepChild {n j : Nat} (h : j<n) (f x : Value) :
  iteratorChild n f x (2*(n-j)) = some .one := by
  have a : 2*(n-j)<2*n+2 := by omega
  simp [iteratorChild,a]

theorem iteratorCallChild {n j : Nat} (h : j<n) (f x : Value) :
  iteratorChild n f x (2*(n-j)-1) = some (.call (.head f) (.iter j f (.head x))) := by
  have a : 2*(n-j)-1<2*n+2 := by omega
  have b : 2*(n-j)-1≠0 := by omega
  have c : 2*(n-j)-1≠2*n+1 := by omega
  have d : (2*(n-j)-1)%2≠0 := by omega
  have e : n-(2*(n-j)-1+1)/2=j := by omega
  simp [iteratorChild,a,b,c,d,e]

theorem iteratorEntryChild (n : Nat) (f x : Value) :
  iteratorChild n f x (2*n+1) = some .one := by
  simp [iteratorChild]

theorem iteratorEndChild (n : Nat) (f x : Value) :
  iteratorChild n f x 0 = some .one := by
  simp [iteratorChild]

#print axioms iteratorStepChild
#print axioms iteratorCallChild
#print axioms iteratorEntryChild
#print axioms iteratorEndChild

/- The selected actual value carries a finite membership witness if its
    abstract value is a symbolic join. The remaining constructors retain
    the actual live captures, not just the corresponding abstract values. -/
mutual
  inductive Witness where
    | num (n : Nat)
    | clos (b : Aperture.Pure.S) (env : EnvW)
    | iter (n : Nat) (f : Witness)
    | joined (h : Family) (i steps : Nat) (child : Witness)
  inductive EnvW where
    | nil
    | cons (v : Witness) (rest : EnvW)
end

mutual
  def Witness.major : Witness → Value
    | .num n => .num n
    | .clos b env => .clos (emit b) env.majors
    | .iter n f => .iter n f.major
    | .joined h _ _ _ => .join h
  def EnvW.majors : EnvW → List Value
    | .nil => []
    | .cons v rest => v.major :: rest.majors
end

mutual
  def Witness.valid : Witness → Prop
    | .num _ => True
    | .clos b env => env.valid ∧ env.majors.length = width (emit b)-1
    | .iter _ f => f.valid
    | .joined h i steps child =>
      verify steps (.member h i) = some child.major ∧ child.valid
  def EnvW.valid : EnvW → Prop
    | .nil => True
    | .cons v rest => v.valid ∧ rest.valid
end

/-- A join continuation wraps the selected computation's result in the
    correct symbolic image family. No alternative member is evaluated. -/
structure JoinReturn where
  h : Family
  i : Nat
  steps : Nat
  selected : Value
  arg : Value

def JoinReturn.valid (r : JoinReturn) : Prop :=
  verify r.steps (.member r.h r.i) = some r.selected

def JoinReturn.wrap (r : JoinReturn) (c : Nat) (ans : Witness) : Witness :=
  .joined (.applyResults r.h r.arg) r.i (r.steps+c+4) ans

theorem JoinReturn.wrapValid {r : JoinReturn} {c : Nat} {ans : Witness}
    (hr : r.valid) (ha : ans.valid)
    (hc : verify c (.invoke r.selected r.arg) = some ans.major) :
    (r.wrap c ans).valid := ⟨memberReceipt hr hc,ha⟩

theorem JoinReturn.wrapReceipt (r : JoinReturn) (c : Nat) (ans : Witness) :
    verify 1 (.invoke (.join r.h) r.arg) = some (r.wrap c ans).major := rfl

-- Root-to-selected-child address suffixes, with the exact argument/head
-- receipts supplied by the caller and the retained join member proof.
structure Opened where
  fn : Witness
  receipt : Receipt
  suffix : List (Nat × Receipt)
  returns : List JoinReturn

def openCall (w : Witness) (x : Value) (r : Receipt) : Opened :=
  match w with
  | .joined h i steps child =>
    let sub := openCall child x ⟨steps,0⟩
    ⟨sub.fn, sub.receipt, (0,r)::(i,emptyReceipt)::sub.suffix,
      sub.returns ++ [⟨h,i,steps,child.major,x⟩]⟩
  | _ => ⟨w,r,[],[]⟩

def follow (c : CostD) (p : List (Nat × Receipt)) : Option CostD :=
  match p with
  | [] => some c
  | (i,r)::p => (next c i r).bind (fun d => follow d p)

theorem followAppend {c d : CostD} {p q : List (Nat × Receipt)}
    (h : follow c p = some d) :
    follow c (p++q) = follow d q := by
  induction p generalizing c with
  | nil => simp [follow] at h; subst d; rfl
  | cons t p ih =>
    rcases t with ⟨i,r⟩
    cases e : next c i r with
    | none => simp [follow,e] at h
    | some w =>
      simp only [follow,e,Option.bind_some] at h
      simp only [List.cons_append,follow,e,Option.bind_some]
      exact ih h

theorem openCallSound {w : Witness} {x : Value} {r : Receipt} {f a : ExprD}
    (hw : w.valid)
    (hf : verify r.left f = some w.major) (hx : verify r.right a = some x) :
    ∃ d e, follow (.call f a) (openCall w x r).suffix = some (.call d e) ∧
      verify (openCall w x r).receipt.left d = some (openCall w x r).fn.major ∧
      verify (openCall w x r).receipt.right e = some x := by
  induction w using Witness.rec (motive_2 := fun _ => True) generalizing r f a with
  | num n => exact ⟨f,a,rfl,hf,hx⟩
  | clos b env ih => exact ⟨f,a,rfl,hf,hx⟩
  | iter n w ih => exact ⟨f,a,rfl,hf,hx⟩
  | joined h i steps child ih =>
    obtain ⟨hm,hv⟩ := hw
    obtain ⟨d,e,hd,he,hx'⟩ := ih (r := ⟨steps,0⟩) (f := .member h i) (a := .head x) hv hm (show verify 0 (.head x)=some x from rfl)
    refine ⟨d,e,?_,he,hx'⟩
    simp [openCall,follow,next,heads,hf,hx,callChild,Receipt.empty,emptyReceipt,Witness.major]
    exact hd
  | nil => trivial
  | cons v e ih ie => trivial

#print axioms JoinReturn.wrapValid
#print axioms openCallSound

def EnvW.get? : EnvW → Nat → Option Witness
  | .nil,_ => none
  | .cons w _,0 => some w
  | .cons _ env,n+1 => env.get? n

def EnvW.take : Nat → EnvW → EnvW
  | 0,_ => .nil
  | _+1,.nil => .nil
  | n+1,.cons w env => .cons w (env.take n)

mutual
  def Witness.actual : Witness → Aperture.Pure.Value
    | .num n => .num n
    | .clos b env => .clos b env.actual
    | .iter n f => .iter n f.actual
    | .joined _ _ _ w => w.actual
  def EnvW.actual : EnvW → Aperture.Pure.Locals
    | .nil => Aperture.Pure.Value.free
    | .cons w env => Aperture.Pure.extend w.actual env.actual
end

/-- A completed receipt for an expression or invocation. -/
structure Answer where
  wit : Witness
  steps : Nat

inductive Finish where
  | evalApp (f x : Nat)
  | closure
  | iterator
  | iterAcc (prior : Nat)
  | joined (r : JoinReturn)

def Finish.run (s : Finish) (a : Answer) : Answer :=
  match s with
  | .evalApp f x => ⟨a.wit, f+x+a.steps+4⟩
  | .closure | .iterator => ⟨a.wit,a.steps+1⟩
  | .iterAcc p => ⟨a.wit,p+a.steps+4⟩
  | .joined r => ⟨r.wrap a.steps a.wit,1⟩

def finish (ks : List Finish) (a : Answer) : Answer :=
  ks.foldl (fun a s => s.run a) a

abbrev Prefix := List (Nat × Receipt)
def slot (p : Prefix) (i : Nat) (r : Receipt := emptyReceipt) : Prefix := p ++ [(i,r)]

inductive K where
  | done
  | arg (x : Aperture.Pure.S) (env : EnvW) (p : Prefix) (post : List Finish) (k : K)
  | fn (f : Answer) (p : Prefix) (post : List Finish) (k : K)
  | more (total j : Nat) (f : Witness) (p : Prefix) (r : Receipt)
      (post : List Finish) (k : K)

inductive Shadow where
  | eval (e : Aperture.Pure.S) (env : EnvW) (p : Prefix) (post : List Finish) (k : K)
  | call (f x : Witness) (p : Prefix) (r : Receipt) (post : List Finish) (k : K)
  | ret (a : Answer) (k : K)

def K.actual : K → Aperture.Pure.Stack
  | .done => .done
  | .arg x env _ _ k => .arg x env.actual k.actual
  | .fn f _ _ k => .fn f.wit.actual k.actual
  | .more total j f _ _ _ k => .more (total-j) f.actual k.actual

def Shadow.actual : Shadow → Aperture.Pure.Config
  | .eval e env _ _ k => .eval e env.actual k.actual
  | .call f x _ _ _ k => .call f.actual x.actual k.actual
  | .ret a k => .ret a.wit.actual k.actual

def Shadow.start (e : Aperture.Pure.S) : Shadow := .eval e .nil (slot [] 1) [] .done

/-- The observer reply argument is ignored except at draw, exactly as in
    the original Pure machine. The result at an actual return state has
    already accumulated its completed WH receipt via bounded finish frames. -/
def sourceStep (reply : Nat) : Shadow → Option Shadow
  | .eval (.var i) env _ post k =>
    (env.get? i).map fun w => .ret (finish post ⟨w,1⟩) k
  | .eval (.lam b) env _ post k =>
    some (.ret (finish post ⟨.clos b (env.take (width (emit b)-1)),1⟩) k)
  | .eval .draw _ _ post k =>
    some (.ret (finish post ⟨.joined .allNumerals reply 1 (.num reply),1⟩) k)
  | .eval (.app f x) env p post k =>
    some (.eval f env (slot p 4) [] (.arg x env p post k))
  | .ret a (.arg x env p post k) =>
    some (.eval x env (slot p 2) [] (.fn a p post k))
  | .ret a (.fn f p post k) =>
    some (.call f.wit a.wit (slot p 0) ⟨f.steps,a.steps⟩
      (.evalApp f.steps a.steps :: post) k)
  | .call f x p r post k =>
    let o := openCall f x.major r
    let p' := p ++ o.suffix
    let post' := o.returns.map Finish.joined ++ post
    match o.fn with
    | .clos b env => some (.eval b (.cons x env) (slot p' 0 o.receipt)
         (.closure :: post') k)
    | .num n => some (.ret (finish post' ⟨.iter n x,1⟩) k)
    | .iter n fw => some (.ret ⟨x,1⟩ (.more n 0 fw p' o.receipt post' k))
    | .joined .. => none
  | .ret a (.more total j f p r post k) =>
    if j<total then
      some (.call f a.wit (slot p (2*(total-j)-1) r) ⟨0,a.steps⟩
        [.iterAcc a.steps] (.more total (j+1) f p r post k))
    else some (.ret (finish (.iterator::post) a) k)
  | .ret _ .done => none

def marker : Shadow → Position
  | .eval (.app _ _) _ p _ _ => (slot p 5,emptyReceipt)
  | .eval _ _ p _ _ => (p,emptyReceipt)
  | .call f x p r _ _ =>
    let o := openCall f x.major r
    let p' := p ++ o.suffix
    match o.fn with
    | .clos .. => (slot p' 1 o.receipt,emptyReceipt)
    | .num _ => (p',o.receipt)
    | .iter n _ => (slot p' (2*n+1) o.receipt,emptyReceipt)
    | .joined .. => (p',o.receipt)
  | .ret _ .done => (slot [] 0,emptyReceipt)
  | .ret _ (.arg _ _ p _ _) => (slot p 3,emptyReceipt)
  | .ret _ (.fn _ p _ _) => (slot p 1,emptyReceipt)
  | .ret _ (.more total j _ p r _ _) => (slot p (2*(total-j)) r,emptyReceipt)

def runShadow (reply : Nat) : Nat → Shadow → List Shadow
  | 0,s => [s]
  | n+1,s => s :: match sourceStep reply s with
                  | none => []
                  | some t => runShadow reply n t

def auditPath (e : Aperture.Pure.S) : List Shadow → Bool
  | [] => true
  | [s] => check (.root (emit e)) (marker s).1 (marker s).2
  | s::t::rest =>
    check (.root (emit e)) (marker s).1 (marker s).2 &&
    decide (comparePosition (marker t) (marker s) = .lt) &&
    auditPath e (t::rest)

open FiniteTrace.CaptureBisimulation (VRel ERel KRel CRel)

theorem vrelRefl (v : Aperture.Pure.Value) : VRel v v := by
  induction v with
  | free n => exact .free n
  | num n => exact .num n
  | iter n f ih => exact .iter ih
  | clos m env ih => exact .clos (fun i _ => ih i)

theorem erelRefl (n : Nat) (env : Aperture.Pure.Locals) : ERel n env env :=
  fun i _ => vrelRefl (env i)

theorem krelRefl (k : Aperture.Pure.Stack) : KRel k k := by
  induction k with
  | done => exact .done
  | arg a env k ih => exact .arg (erelRefl _ _) ih
  | fn f k ih => exact .fn (vrelRefl _) ih
  | more n f k ih => exact .more (vrelRefl _) ih

theorem crelRefl (c : Aperture.Pure.Config) : CRel c c := by
  cases c with
  | eval m env k => exact .eval (erelRefl _ _) (krelRefl _)
  | ret v k => exact .ret (vrelRefl _) (krelRefl _)
  | call f a k => exact .call (vrelRefl _) (vrelRefl _) (krelRefl _)

theorem Finish.actual (s : Finish) (a : Answer) :
    (s.run a).wit.actual = a.wit.actual := by
  cases s <;> rfl

theorem finishActual (ks : List Finish) (a : Answer) :
    (finish ks a).wit.actual = a.wit.actual := by
  induction ks generalizing a with
  | nil => rfl
  | cons k ks ih =>
    change (finish ks (k.run a)).wit.actual = a.wit.actual
    rw [ih,Finish.actual]

theorem openCallActual (w : Witness) (x : Value) (r : Receipt) :
    (openCall w x r).fn.actual = w.actual := by
  induction w using Witness.rec (motive_2 := fun _ => True) generalizing r with
  | num _ | clos _ _ _ | iter _ _ _ => rfl
  | joined h i n c ih => exact ih _
  | nil | cons _ _ _ _ => trivial

theorem getActual {env : EnvW} {i : Nat} {w : Witness} (h : env.get? i = some w) :
    env.actual i = w.actual := by
  induction env using EnvW.rec (motive_1 := fun _ => True) generalizing i with
  | num _ | clos _ _ _ | iter _ _ _ | joined _ _ _ _ _ => trivial
  | nil => simp [EnvW.get?] at h
  | cons v env _ ih =>
    cases i with
    | zero =>
      simp only [EnvW.get?,Option.some.injEq] at h
      subst w
      rfl
    | succ i => exact ih h

theorem takeActual (env : EnvW) (n i : Nat) (h : i<n) :
    (env.take n).actual i = env.actual i := by
  induction env using EnvW.rec (motive_1 := fun _ => True) generalizing n i with
  | num _ | clos _ _ _ | iter _ _ _ | joined _ _ _ _ _ => trivial
  | nil => cases n <;> rfl
  | cons w env _ ih =>
    cases n with
    | zero => omega
    | succ n =>
      cases i with
      | zero => rfl
      | succ i => exact ih n i (by omega)

theorem emittedWidth (e : Aperture.Pure.S) :
    width (emit e) = FiniteTrace.CaptureBisimulation.width e := by
  induction e <;> simp_all [width,emit,FiniteTrace.CaptureBisimulation.width]

/-- Each constructor is exactly the corresponding Native Pure Runs rule,
    with the tree/continuation premises removed. A draw carries its actual
    numeric reply, all other rules ignore that field. -/
inductive NativeStep (n : Nat) : Aperture.Pure.Config → Aperture.Pure.Config → Prop where
  | var {env k i} : NativeStep n (.eval (.var i) env k) (.ret (env i) k)
  | lam {env k m} : NativeStep n (.eval (.lam m) env k) (.ret (.clos m env) k)
  | app {env k f x} : NativeStep n (.eval (.app f x) env k) (.eval f env (.arg x env k))
  | draw {env k} : NativeStep n (.eval .draw env k) (.ret (.num n) k)
  | arg {env k x f} : NativeStep n (.ret f (.arg x env k)) (.eval x env (.fn f k))
  | fn {k f x} : NativeStep n (.ret x (.fn f k)) (.call f x k)
  | beta {env k m x} : NativeStep n (.call (.clos m env) x k) (.eval m (Aperture.Pure.extend x env) k)
  | num {k i f} : NativeStep n (.call (.num i) f k) (.ret (.iter i f) k)
  | iter {k i f x} : NativeStep n (.call (.iter i f) x k) (.ret x (.more i f k))
  | stepIter {k i f x} : NativeStep n (.ret x (.more (i+1) f k)) (.call f x (.more i f k))
  | endIter {k f x} : NativeStep n (.ret x (.more 0 f k)) (.ret x k)

theorem nativeStepTransport {n : Nat} {s s' t : Aperture.Pure.Config}
    (h : NativeStep n s s') (r : CRel s t) :
    ∃ t', NativeStep n t t' ∧ CRel s' t' := by
  cases h with
  | var => cases r with | eval hr hk => exact ⟨_,.var,.ret (hr _ (by simp [FiniteTrace.CaptureBisimulation.width])) hk⟩
  | lam => cases r with | eval hr hk => exact ⟨_,.lam,.ret (.clos hr) hk⟩
  | app => cases r with | eval hr hk => exact ⟨_,.app,.eval (hr.restrict (Nat.le_max_left _ _)) (.arg (hr.restrict (Nat.le_max_right _ _)) hk)⟩
  | draw => cases r with | eval _ hk => exact ⟨_,.draw,.ret (.num _) hk⟩
  | arg => cases r with | ret hv hk => cases hk with | arg hr hk => exact ⟨_,.arg,.eval hr (.fn hv hk)⟩
  | fn => cases r with | ret hv hk => cases hk with | fn hf hk => exact ⟨_,.fn,.call hf hv hk⟩
  | beta => cases r with | call hf hx hk => cases hf with | clos hr => exact ⟨_,.beta,.eval (FiniteTrace.CaptureBisimulation.ERel.extend hr hx) hk⟩
  | num => cases r with | call hf hx hk => cases hf; exact ⟨_,.num,.ret (.iter hx) hk⟩
  | iter => cases r with | call hf hx hk => cases hf with | iter hf => exact ⟨_,.iter,.ret hx (.more hf hk)⟩
  | stepIter => cases r with | ret hx hk => cases hk with | more hf hk => exact ⟨_,.stepIter,.call hf hx (.more hf hk)⟩
  | endIter => cases r with | ret hx hk => cases hk with | more _ hk => exact ⟨_,.endIter,.ret hx hk⟩

theorem shadowStepNative {n : Nat} {s t : Shadow} (h : sourceStep n s = some t) :
    ∃ t', NativeStep n s.actual t' ∧ CRel t' t.actual := by
  cases s with
  | eval m env p post k =>
    cases m with
    | var i =>
      cases e : env.get? i with
      | none => simp [sourceStep,e] at h
      | some w =>
        simp only [sourceStep,e,Option.map_some,Option.some.injEq] at h
        subst t
        refine ⟨_,.var,?_⟩
        simp [Shadow.actual,finishActual,getActual e]
        exact crelRefl _
    | lam b =>
      simp only [sourceStep,Option.some.injEq] at h
      subst t
      refine ⟨_,.lam,?_⟩
      simp only [Shadow.actual,finishActual,Witness.actual]
      apply CRel.ret ?_ (krelRefl _)
      apply VRel.clos
      intro i hi
      rw [takeActual _ _ _ (by rwa [emittedWidth])]
      exact vrelRefl _
    | app f x =>
      simp only [sourceStep,Option.some.injEq] at h
      subst t
      exact ⟨_,.app,crelRefl _⟩
    | draw =>
      simp only [sourceStep,Option.some.injEq] at h
      subst t
      refine ⟨_,.draw,?_⟩
      simp only [Shadow.actual,finishActual,Witness.actual]
      exact crelRefl _
  | call f x p r post k =>
    have he := openCallActual f x.major r
    generalize ho : openCall f x.major r = o at h he
    have he' : f.actual = o.fn.actual := he.symm
    cases ofn : o.fn with
    | joined => simp [sourceStep,ho,ofn] at h
    | clos b env =>
      simp only [sourceStep,ho,ofn,Option.some.injEq] at h
      subst t
      simp only [Shadow.actual,he',ofn,Witness.actual]
      exact ⟨_,.beta,crelRefl _⟩
    | num i =>
      simp only [sourceStep,ho,ofn,Option.some.injEq] at h
      subst t
      simp only [Shadow.actual,he',ofn,Witness.actual,finishActual]
      exact ⟨_,.num,crelRefl _⟩
    | iter i fw =>
      simp only [sourceStep,ho,ofn,Option.some.injEq] at h
      subst t
      simp only [Shadow.actual,he',ofn,Witness.actual,K.actual,Nat.sub_zero]
      exact ⟨_,.iter,crelRefl _⟩
  | ret a k =>
    cases k with
    | done => simp [sourceStep] at h
    | arg x env p post k =>
      simp only [sourceStep,Option.some.injEq] at h
      subst t
      exact ⟨_,.arg,crelRefl _⟩
    | fn f p post k =>
      simp only [sourceStep,Option.some.injEq] at h
      subst t
      exact ⟨_,.fn,crelRefl _⟩
    | more total j f p r post k =>
      by_cases hj : j<total
      · simp [sourceStep,hj] at h
        subst t
        simp only [Shadow.actual,K.actual]
        rw [show total-j=total-(j+1)+1 by omega]
        exact ⟨_,.stepIter,crelRefl _⟩
      · simp [sourceStep,hj] at h
        subst t
        simp only [Shadow.actual,K.actual,finishActual,show total-j=0 by omega]
        exact ⟨_,.endIter,crelRefl _⟩

#print axioms nativeStepTransport
#print axioms shadowStepNative

def pathTags (p : Prefix) : List Nat := p.map Prod.fst

def Below (p q : Prefix) : Prop :=
  ∀ a b : List Nat, pathCmp (pathTags p ++ a) (pathTags q ++ b) = .lt

theorem pathCmpPrefix (p a b : List Nat) :
    pathCmp (p++a) (p++b) = pathCmp a b := by
  induction p with
  | nil => rfl
  | cons x p ih => simpa [pathCmp] using ih

theorem belowSlots (p : Prefix) {i j : Nat} (h : i<j) (r s : Receipt) :
    Below (slot p i r) (slot p j s) := by
  intro a b
  simp only [slot,pathTags,List.map_append,List.map_cons,List.map_nil,List.append_assoc,List.cons_append,List.nil_append]
  rw [pathCmpPrefix]
  simp [pathCmp,Nat.compare_eq_lt.mpr h]

theorem Below.extendRight {p q : Prefix} (h : Below p q) (r : Prefix) :
    Below p (q++r) := by
  intro a b
  simp only [pathTags,List.map_append,List.append_assoc]
  exact h a (pathTags r ++ b)

theorem Below.extendLeft {p q : Prefix} (h : Below p q) (r : Prefix) :
    Below (p++r) q := by
  intro a b
  simp only [pathTags,List.map_append,List.append_assoc]
  exact h (pathTags r ++ a) b

def K.boundary : K → Prefix
  | .done => slot [] 0
  | .arg _ _ p _ _ => slot p 3
  | .fn _ p _ _ => slot p 1
  | .more n j _ p r _ _ => slot p (2*(n-j)) r

def K.good : K → Prop
  | .done => True
  | .arg _ _ p _ k => Below k.boundary p ∧ k.good
  | .fn _ p _ k => Below k.boundary p ∧ k.good
  | .more n j _ p _ _ k => j≤n ∧ Below k.boundary p ∧ k.good

def Shadow.good : Shadow → Prop
  | .eval _ _ p _ k | .call _ _ p _ _ k => Below k.boundary p ∧ k.good
  | .ret _ k => k.good

theorem startGood (e : Aperture.Pure.S) : (Shadow.start e).good :=
  ⟨belowSlots [] (by decide) _ _,trivial⟩

theorem evalMarkerExtends (e : Aperture.Pure.S) (env : EnvW) (p : Prefix)
    (post : List Finish) (k : K) :
    ∃ q, (marker (.eval e env p post k)).1 = p++q := by
  cases e with
  | var _ | lam _ | draw => exact ⟨[],by simp [marker]⟩
  | app _ _ => exact ⟨[(5,emptyReceipt)],rfl⟩

theorem callMarkerExtends (f x : Witness) (p : Prefix) (r : Receipt)
    (post : List Finish) (k : K) :
    ∃ q, (marker (.call f x p r post k)).1 = p++q := by
  generalize h : openCall f x.major r = o
  cases e : o.fn <;> simp only [marker,h,e,slot,List.append_assoc]
  all_goals first | exact ⟨_,rfl⟩

theorem retMarker (a : Answer) (k : K) : (marker (.ret a k)).1 = k.boundary := by
  cases k <;> rfl

theorem belowCompare {s t : Shadow} {p q : Prefix}
    (h : Below p q)
    (hs : ∃ a, (marker s).1 = q++a)
    (ht : ∃ b, (marker t).1 = p++b) :
    comparePosition (marker t) (marker s) = .lt := by
  obtain ⟨a,ha⟩ := hs
  obtain ⟨b,hb⟩ := ht
  simp only [comparePosition,tags,ha,hb,List.map_append]
  exact h _ _

theorem stepGoodDecrease {s t : Shadow} {n : Nat}
    (hs : s.good) (h : sourceStep n s = some t) :
    t.good ∧ comparePosition (marker t) (marker s) = .lt := by
  cases s with
  | eval e env p post k =>
    obtain ⟨hp,hk⟩ := hs
    have old := evalMarkerExtends e env p post k
    cases e with
    | var i =>
      cases eq : env.get? i with
      | none => simp [sourceStep,eq] at h
      | some w =>
        simp only [sourceStep,eq,Option.map_some,Option.some.injEq] at h
        subst t
        exact ⟨hk,belowCompare hp old ⟨[],by simp [retMarker]⟩⟩
    | lam b =>
      simp only [sourceStep,Option.some.injEq] at h
      subst t
      exact ⟨hk,belowCompare hp old ⟨[],by simp [retMarker]⟩⟩
    | draw =>
      simp only [sourceStep,Option.some.injEq] at h
      subst t
      exact ⟨hk,belowCompare hp old ⟨[],by simp [retMarker]⟩⟩
    | app f x =>
      simp only [sourceStep,Option.some.injEq] at h
      subst t
      refine ⟨⟨belowSlots p (by decide) _ _,hp,hk⟩,?_⟩
      exact belowCompare (belowSlots p (by decide : 4<5) emptyReceipt emptyReceipt) ⟨[],by simp [marker,slot]⟩ (evalMarkerExtends ..)
  | call f x p r post k =>
    obtain ⟨hp,hk⟩ := hs
    have old := callMarkerExtends f x p r post k
    generalize ho : openCall f x.major r = o at h
    have hp' := hp.extendRight o.suffix
    cases fn : o.fn with
    | joined => simp [sourceStep,ho,fn] at h
    | num i =>
      simp only [sourceStep,ho,fn,Option.some.injEq] at h
      subst t
      exact ⟨hk,belowCompare hp old ⟨[],by simp [retMarker]⟩⟩
    | clos b env =>
      simp only [sourceStep,ho,fn,Option.some.injEq] at h
      subst t
      refine ⟨⟨hp'.extendRight [(0,o.receipt)],hk⟩,?_⟩
      exact belowCompare (belowSlots (p++o.suffix) (by decide : 0<1) o.receipt o.receipt) ⟨[],by simp [marker,ho,fn,slot]⟩ (evalMarkerExtends ..)
    | iter i fw =>
      simp only [sourceStep,ho,fn,Option.some.injEq] at h
      subst t
      refine ⟨⟨Nat.zero_le _,hp',hk⟩,?_⟩
      exact belowCompare (belowSlots (p++o.suffix) (by omega : 2*i<2*i+1) o.receipt o.receipt) ⟨[],by simp [marker,ho,fn,slot]⟩ ⟨[],by simp [marker,slot]⟩
  | ret a k =>
    cases k with
    | done => simp [sourceStep] at h
    | arg x env p post k =>
      obtain ⟨hp,hk⟩ := hs
      simp only [sourceStep,Option.some.injEq] at h
      subst t
      refine ⟨⟨belowSlots p (by decide : 1<2) _ _,hp,hk⟩,?_⟩
      exact belowCompare (belowSlots p (by decide : 2<3) emptyReceipt emptyReceipt) ⟨[],by simp [marker,slot]⟩ (evalMarkerExtends ..)
    | fn f p post k =>
      obtain ⟨hp,hk⟩ := hs
      simp only [sourceStep,Option.some.injEq] at h
      subst t
      refine ⟨⟨hp.extendRight [(0,emptyReceipt)],hk⟩,?_⟩
      exact belowCompare (belowSlots p (by decide : 0<1) emptyReceipt emptyReceipt) ⟨[],by simp [marker,slot]⟩ (callMarkerExtends ..)
    | more total j f p r post k =>
      obtain ⟨hj,hp,hk⟩ := hs
      by_cases hlt : j<total
      · simp [sourceStep,hlt] at h
        subst t
        refine ⟨⟨belowSlots p (by omega : 2*(total-(j+1)) < 2*(total-j)-1) _ _,by omega,hp,hk⟩,?_⟩
        exact belowCompare (belowSlots p (by omega : 2*(total-j)-1 < 2*(total-j)) r r) ⟨[],by simp [marker,slot]⟩ (callMarkerExtends ..)
      · simp [sourceStep,hlt] at h
        subst t
        exact ⟨hk,belowCompare hp ⟨[(2*(total-j),r)],rfl⟩ ⟨[],by simp [retMarker]⟩⟩

#print axioms stepGoodDecrease

def Answer.OK (d : ExprD) (a : Answer) : Prop :=
  a.wit.valid ∧ verify a.steps d = some a.wit.major

theorem finishAppend (a : Answer) (p q : List Finish) :
    finish (p++q) a = finish q (finish p a) := by simp [finish,List.foldl_append]

theorem openCallReturn {w : Witness} {x : Value} {r : Receipt} {a : Answer}
    (hw : w.valid)
    (ha : a.OK (.invoke (openCall w x r).fn.major x)) :
    (finish ((openCall w x r).returns.map Finish.joined) a).OK (.invoke w.major x) := by
  induction w using Witness.rec (motive_2 := fun _ => True) generalizing r a with
  | num n | clos _ _ _ | iter _ _ _ => exact ha
  | joined h i steps child ih =>
    obtain ⟨hm,hv⟩ := hw
    have hh := ih (r := ⟨steps,0⟩) hv ha
    let b := finish ((openCall child x ⟨steps,0⟩).returns.map Finish.joined) a
    have hb : b.OK (.invoke child.major x) := hh
    change (finish (((openCall child x ⟨steps,0⟩).returns ++ [(⟨h,i,steps,child.major,x⟩ : JoinReturn)]).map Finish.joined) a).OK (.invoke (.join h) x)
    rw [List.map_append,finishAppend]
    change (Finish.run (.joined ⟨h,i,steps,child.major,x⟩) b).OK (.invoke (.join h) x)
    exact ⟨JoinReturn.wrapValid hm hb.1 hb.2,rfl⟩
  | nil | cons _ _ _ _ => trivial

theorem markerFromFollow {root c : CostD} {p q : Prefix} {r : Receipt}
    (h : follow root p = some c)
    (hq : check c q r = true) : check root (p++q) r = true := by
  induction p generalizing root with
  | nil => simp [follow] at h; subst c; exact hq
  | cons a p ih =>
    rcases a with ⟨i,s⟩
    cases e : next root i s with
    | none => simp [follow,e] at h
    | some d =>
      simp only [follow,e,Option.bind_some] at h
      simp only [List.cons_append,check,e]
      exact ih h

theorem followSlot {root c d : CostD} {p : Prefix} {i : Nat} {r : Receipt}
    (h : follow root p = some c) (s : next c i r = some d) :
    follow root (slot p i r) = some d := by
  rw [slot,followAppend h]
  simp [follow,s]

theorem markerFromLeaf {root c : CostD} {p : Prefix} {r : Receipt}
    (h : follow root p = some c) (hl : leaf c r = true) :
    check root p r = true := by
  simpa using markerFromFollow (q := []) h hl

theorem markerFromSlot {root c : CostD} {p : Prefix} {i : Nat} {r : Receipt}
    (h : follow root p = some c) (hs : next c i r = some .one) :
    check root (slot p i r) emptyReceipt = true :=
  markerFromLeaf (followSlot h hs) rfl

theorem closureAnswer {b : Aperture.Pure.S} {env : EnvW} {x : Witness} {a : Answer}
    (h : a.OK (.eval (emit b) (x.major::env.majors))) :
    ((Finish.closure).run a).OK (.invoke (.clos (emit b) env.majors) x.major) :=
  ⟨h.1,prependReceipt rfl h.2⟩

theorem iteratorAnswer {n : Nat} {f x : Value} {a : Answer}
    (h : a.OK (.iter n f (.head x))) :
    ((Finish.iterator).run a).OK (.invoke (.iter n f) x) :=
  ⟨h.1,prependReceipt rfl h.2⟩

theorem iterAccAnswer {n prior : Nat} {f x y : Value} {a : Answer}
    (hp : verify prior (.iter n f (.head x)) = some y)
    (h : a.OK (.invoke f y)) :
    ((Finish.iterAcc prior).run a).OK (.iter (n+1) f (.head x)) :=
  ⟨h.1,iterReceipt hp h.2⟩

theorem applicationAnswer {f x : Expr} {env : List Value} {fv xv : Value} {a : Answer} {i j : Nat}
    (hf : verify i (.eval f env) = some fv) (hx : verify j (.eval x env) = some xv)
    (ha : a.OK (.invoke fv xv)) :
    ((Finish.evalApp i j).run a).OK (.eval (.app f x) env) := by
  refine ⟨ha.1,?_⟩
  have q := prependReceipt (d := .eval (.app f x) env) rfl (applyReceipt hf hx ha.2)
  change verify (i+j+a.steps+4) (.eval (.app f x) env) = some a.wit.major
  simpa only [show 1+i+1+j+1+a.steps+1=i+j+a.steps+4 by omega] using q

#print axioms openCallReturn
#print axioms markerFromSlot
#print axioms iterAccAnswer
#print axioms applicationAnswer

theorem openCallValid {w : Witness} (h : w.valid) (x : Value) (r : Receipt) :
    (openCall w x r).fn.valid := by
  induction w using Witness.rec (motive_2 := fun _ => True) generalizing r with
  | num _ | clos _ _ _ | iter _ _ _ => exact h
  | joined h i n child ih => exact ih h.2 _
  | nil | cons _ _ _ _ => trivial

theorem envLookup {env : EnvW} {i : Nat} (he : env.valid) (hi : i < env.majors.length) :
    ∃ w, env.get? i = some w ∧ env.majors[i]? = some w.major ∧ w.valid := by
  induction env using EnvW.rec (motive_1 := fun _ => True) generalizing i with
  | num _ | clos _ _ _ | iter _ _ _ | joined _ _ _ _ _ => trivial
  | nil => simp [EnvW.majors] at hi
  | cons w env _ ih =>
    cases i with
    | zero => exact ⟨w,rfl,rfl,he.1⟩
    | succ i =>
      exact ih he.2 (by simp [EnvW.majors] at hi; omega)

theorem envLookupValid {env : EnvW} {i : Nat} {w : Witness} (he : env.valid)
    (h : env.get? i = some w) : env.majors[i]? = some w.major ∧ w.valid := by
  induction env using EnvW.rec (motive_1 := fun _ => True) generalizing i with
  | num _ | clos _ _ _ | iter _ _ _ | joined _ _ _ _ _ => trivial
  | nil => simp [EnvW.get?] at h
  | cons v env _ ih =>
    cases i with
    | zero =>
      simp only [EnvW.get?,Option.some.injEq] at h
      subst w
      exact ⟨rfl,he.1⟩
    | succ i => exact ih he.2 h

theorem envTake {env : EnvW} (h : env.valid) (n : Nat) :
    (env.take n).valid ∧ (env.take n).majors = env.majors.take n := by
  induction env using EnvW.rec (motive_1 := fun _ => True) generalizing n with
  | num _ | clos _ _ _ | iter _ _ _ | joined _ _ _ _ _ => trivial
  | nil => cases n <;> exact ⟨trivial,rfl⟩
  | cons v env _ ih =>
    cases n with
    | zero => exact ⟨trivial,rfl⟩
    | succ n =>
      obtain ⟨hv,hm⟩ := ih h.2 n
      exact ⟨⟨h.1,hv⟩,by simp [EnvW.take,EnvW.majors,hm]⟩

def K.Accept (root : CostD) : K → Answer → Prop
  | .done,a => a.wit.valid ∧ follow root (slot [] 0) = some .one
  | .arg x env p post k,a =>
    ∃ f : Expr,
      follow root p = some (.eval (.app f (emit x)) env.majors) ∧
      env.valid ∧ width (emit x) ≤ env.majors.length ∧
      a.OK (.eval f env.majors) ∧
      ∀ b, b.OK (.eval (.app f (emit x)) env.majors) → K.Accept root k (finish post b)
  | .fn f p post k,a =>
    ∃ (fe xe : Expr) (env : List Value),
      follow root p = some (.eval (.app fe xe) env) ∧
      f.OK (.eval fe env) ∧ a.OK (.eval xe env) ∧
      ∀ b, b.OK (.eval (.app fe xe) env) → K.Accept root k (finish post b)
  | .more total j f p r post k,a =>
    ∃ (fd xd : ExprD) (x0 : Value),
      follow root p = some (.call fd xd) ∧
      verify r.left fd = some (.iter total f.major) ∧ verify r.right xd = some x0 ∧
      f.valid ∧ j≤total ∧ a.OK (.iter j f.major (.head x0)) ∧
      ∀ b, b.OK (.invoke (.iter total f.major) x0) → K.Accept root k (finish post b)

def Shadow.safe (root : CostD) : Shadow → Prop
  | .eval e env p post k =>
    follow root p = some (.eval (emit e) env.majors) ∧
    env.valid ∧ width (emit e) ≤ env.majors.length ∧
    ∀ a, a.OK (.eval (emit e) env.majors) → K.Accept root k (finish post a)
  | .call f x p r post k =>
    ∃ fd xd, follow root p = some (.call fd xd) ∧
      verify r.left fd = some f.major ∧ verify r.right xd = some x.major ∧
      f.valid ∧ x.valid ∧
      ∀ a, a.OK (.invoke f.major x.major) → K.Accept root k (finish post a)
  | .ret a k => K.Accept root k a

theorem startSafe {e : Aperture.Pure.S} (closed : width (emit e)=0) :
    (Shadow.start e).safe (.root (emit e)) := by
  refine ⟨rfl,trivial,by simp [EnvW.majors,closed],?_⟩
  intro a ha
  exact ⟨ha.1,rfl⟩

theorem selectedCall {root : CostD} {p : Prefix} {fd xd : ExprD} {f x : Witness} {r : Receipt}
    (hp : follow root p = some (.call fd xd)) (hf : verify r.left fd = some f.major)
    (hx : verify r.right xd = some x.major) (hv : f.valid) :
    ∃ d e, follow root (p++(openCall f x.major r).suffix) = some (.call d e) ∧
      verify (openCall f x.major r).receipt.left d = some (openCall f x.major r).fn.major ∧
      verify (openCall f x.major r).receipt.right e = some x.major := by
  obtain ⟨d,e,hp',hf',hx'⟩ := openCallSound hv hf hx
  exact ⟨d,e,by rw [followAppend hp]; exact hp',hf',hx'⟩

theorem callNext {fd xd : ExprD} {f x : Value} {r : Receipt} {i : Nat}
    (hf : verify r.left fd = some f) (hx : verify r.right xd = some x) :
    next (.call fd xd) i r = callChild f x i := by
  simp [next,heads,hf,hx]

theorem stepSafe {root : CostD} {s t : Shadow} {n : Nat}
    (hs : s.safe root) (h : sourceStep n s = some t) : t.safe root := by
  cases s with
  | eval e env p post k =>
    obtain ⟨hp,he,hl,hk⟩ := hs
    cases e with
    | var i =>
      cases ef : env.get? i with
      | none => simp [sourceStep,ef] at h
      | some w =>
        simp only [sourceStep,ef,Option.map_some,Option.some.injEq] at h
        subst t
        obtain ⟨hm,hv⟩ := envLookupValid he ef
        apply hk
        exact ⟨hv,by simp [verify,run,step,emit,hm,result]⟩
    | lam b =>
      simp only [sourceStep,Option.some.injEq] at h
      subst t
      obtain ⟨hv,hm⟩ := envTake he (width (emit b)-1)
      apply hk
      refine ⟨⟨hv,?_⟩,?_⟩
      · rw [hm,List.length_take]
        exact Nat.min_eq_left hl
      · simp [verify,run,step,result,emit,Witness.major,hm]
    | draw =>
      simp only [sourceStep,Option.some.injEq] at h
      subst t
      apply hk
      exact ⟨⟨rfl,trivial⟩,rfl⟩
    | app f x =>
      simp only [sourceStep,Option.some.injEq] at h
      subst t
      have hp' := followSlot hp (show next (.eval (emit (.app f x)) env.majors) 4 emptyReceipt = some (.eval (emit f) env.majors) from rfl)
      refine ⟨hp',he,by exact Nat.le_trans (Nat.le_max_left _ _) hl,?_⟩
      intro a ha
      exact ⟨emit f,hp,he,Nat.le_trans (Nat.le_max_right _ _) hl,ha,hk⟩
  | call f x p r post k =>
    obtain ⟨fd,xd,hp,hf,hx,hv,hvx,hk⟩ := hs
    obtain ⟨d,e,hp',hf',hx'⟩ := selectedCall hp hf hx hv
    have hv' := openCallValid hv x.major r
    have ret := @openCallReturn f x.major r
    generalize ho : openCall f x.major r = o at h hp' hf' hx' hv' ret
    have hpost : ∀ a, a.OK (.invoke o.fn.major x.major) → K.Accept root k (finish (o.returns.map Finish.joined ++ post) a) := by
      intro a ha
      rw [finishAppend]
      exact hk _ (ret hv ha)
    cases ofn : o.fn with
    | joined => simp [sourceStep,ho,ofn] at h
    | clos b env =>
      simp only [sourceStep,ho,ofn,Option.some.injEq] at h
      subst t
      simp only [ofn,Witness.major,Witness.valid] at hf' hv' hpost
      refine ⟨followSlot hp' ((callNext hf' hx').trans rfl),⟨hvx,hv'.1⟩,?_,?_⟩
      · simp only [EnvW.majors,List.length_cons,hv'.2]
        omega
      · intro a ha
        exact hpost _ (closureAnswer ha)
    | num i =>
      simp only [sourceStep,ho,ofn,Option.some.injEq] at h
      subst t
      apply hpost
      rw [show o.fn.major = .num i by rw [ofn]; rfl]
      exact ⟨hvx,rfl⟩
    | iter i fw =>
      simp only [sourceStep,ho,ofn,Option.some.injEq] at h
      subst t
      simp only [ofn,Witness.major,Witness.valid] at hf' hv' hpost
      exact ⟨d,e,x.major,hp',hf',hx',hv',Nat.zero_le _,⟨hvx,rfl⟩,hpost⟩
  | ret a k =>
    cases k with
    | done => simp [sourceStep] at h
    | arg x env p post k =>
      obtain ⟨f,hp,he,hl,ha,hk⟩ := hs
      simp only [sourceStep,Option.some.injEq] at h
      subst t
      refine ⟨followSlot hp rfl,he,hl,?_⟩
      intro b hb
      exact ⟨f,emit x,env.majors,hp,ha,hb,hk⟩
    | fn f p post k =>
      obtain ⟨fe,xe,env,hp,hf,ha,hk⟩ := hs
      simp only [sourceStep,Option.some.injEq] at h
      subst t
      refine ⟨.eval fe env,.eval xe env,followSlot hp rfl,hf.2,ha.2,hf.1,ha.1,?_⟩
      intro b hb
      exact hk _ (applicationAnswer hf.2 ha.2 hb)
    | more total j f p r post k =>
      obtain ⟨fd,xd,x0,hp,hf,hx,hv,hj,ha,hk⟩ := hs
      by_cases hl : j<total
      · simp [sourceStep,hl] at h
        subst t
        have hp' := followSlot hp ((callNext hf hx).trans (iteratorCallChild hl _ _))
        refine ⟨.head f.major,.iter j f.major (.head x0),hp',rfl,ha.2,hv,ha.1,?_⟩
        intro b hb
        exact ⟨fd,xd,x0,hp,hf,hx,hv,by omega,iterAccAnswer ha.2 hb,hk⟩
      · simp [sourceStep,hl] at h
        subst t
        have eq : j=total := by omega
        subst j
        exact hk _ (iteratorAnswer ha)

#print axioms startSafe
#print axioms stepSafe

theorem markerSafe {root : CostD} {s : Shadow} (hs : s.safe root) :
    check root (marker s).1 (marker s).2 = true := by
  cases s with
  | eval e env p post k =>
    obtain ⟨hp,he,hl,hk⟩ := hs
    cases e with
    | var _ | lam _ | draw => exact markerFromLeaf hp rfl
    | app f x => exact markerFromSlot hp rfl
  | call f x p r post k =>
    obtain ⟨fd,xd,hp,hf,hx,hv,hvx,hk⟩ := hs
    obtain ⟨d,e,hp',hf',hx'⟩ := selectedCall hp hf hx hv
    generalize ho : openCall f x.major r = o at hp' hf' hx'
    cases ofn : o.fn with
    | num i =>
      simp only [marker,ho,ofn]
      simp only [ofn,Witness.major] at hf'
      exact markerFromLeaf hp' (by simp [leaf,heads,hf',hx'])
    | clos b env =>
      simp only [marker,ho,ofn]
      simp only [ofn,Witness.major] at hf'
      exact markerFromSlot hp' ((callNext hf' hx').trans rfl)
    | iter i fw =>
      simp only [marker,ho,ofn]
      simp only [ofn,Witness.major] at hf'
      exact markerFromSlot hp' ((callNext hf' hx').trans (iteratorEntryChild ..))
    | joined h i steps child =>
      -- The opening always stops at a nonjoin constructor.
      have impossible (w : Witness) (x : Value) (r : Receipt) :
          ∀ h i steps child, (openCall w x r).fn ≠ .joined h i steps child := by
        induction w using Witness.rec (motive_2 := fun _ => True) generalizing r with
        | num _ | clos _ _ _ | iter _ _ _ => simp [openCall]
        | joined h' i' n' child' ih => exact ih _
        | nil | cons _ _ _ _ => trivial
      exact False.elim (impossible f x.major r h i steps child (ho ▸ ofn))
  | ret a k =>
    cases k with
    | done => exact markerFromLeaf hs.2 rfl
    | arg x env p post k =>
      obtain ⟨f,hp,he,hl,ha,hk⟩ := hs
      exact markerFromSlot hp rfl
    | fn f p post k =>
      obtain ⟨fe,xe,env,hp,hf,ha,hk⟩ := hs
      exact markerFromSlot hp rfl
    | more total j f p r post k =>
      obtain ⟨fd,xd,x0,hp,hf,hx,hv,hj,ha,hk⟩ := hs
      by_cases hlt : j<total
      · exact markerFromSlot hp ((callNext hf hx).trans (iteratorStepChild hlt _ _))
      · have eq : j=total := by omega
        subst j
        simp only [marker,Nat.sub_self,Nat.mul_zero]
        exact markerFromSlot hp ((callNext hf hx).trans (iteratorEndChild ..))

inductive Trace (e : Aperture.Pure.S) : Shadow → Prop where
  | start : Trace e (Shadow.start e)
  | step {s t} (n : Nat) : Trace e s → sourceStep n s = some t → Trace e t

theorem traceInvariant {e : Aperture.Pure.S} (closed : width (emit e)=0)
    {s : Shadow} (h : Trace e s) :
    s.safe (.root (emit e)) ∧ s.good ∧ check (.root (emit e)) (marker s).1 (marker s).2 = true := by
  induction h with
  | start => exact ⟨startSafe closed,startGood e,markerSafe (startSafe closed)⟩
  | step n _ hs ih =>
    have hsafe := stepSafe ih.1 hs
    exact ⟨hsafe,(stepGoodDecrease ih.2.1 hs).1,markerSafe hsafe⟩

theorem traceDescent {e : Aperture.Pure.S} (closed : width (emit e)=0)
    {s t : Shadow} {n : Nat} (hr : Trace e s) (hs : sourceStep n s = some t) :
    check (.root (emit e)) (marker s).1 (marker s).2 = true ∧
    check (.root (emit e)) (marker t).1 (marker t).2 = true ∧
    comparePosition (marker t) (marker s) = .lt :=
  ⟨(traceInvariant closed hr).2.2,(traceInvariant closed (.step n hr hs)).2.2,
    (stepGoodDecrease (traceInvariant closed hr).2.1 hs).2⟩

#print axioms markerSafe
#print axioms traceInvariant
#print axioms traceDescent

theorem openCallNonjoin (w : Witness) (x : Value) (r : Receipt) :
    ∀ h i steps child, (openCall w x r).fn ≠ .joined h i steps child := by
  induction w using Witness.rec (motive_2 := fun _ => True) generalizing r with
  | num _ | clos _ _ _ | iter _ _ _ => simp [openCall]
  | joined h' i' n' child' ih => exact ih _
  | nil | cons _ _ _ _ => trivial

theorem shadowProgress {root : CostD} {s : Shadow} (hs : s.safe root) (n : Nat) :
    (∃ a, s = .ret a .done) ∨ ∃ t, sourceStep n s = some t := by
  cases s with
  | eval e env p post k =>
    obtain ⟨hp,he,hl,hk⟩ := hs
    cases e with
    | var i =>
      obtain ⟨w,hw,_,_⟩ := envLookup (i := i) he (by simp [emit,width] at hl; omega)
      right
      simp only [sourceStep,hw,Option.map_some]
      exact ⟨_,rfl⟩
    | lam b | app _ _ | draw => exact Or.inr ⟨_,rfl⟩
  | call f x p r post k =>
    right
    cases h : (openCall f x.major r).fn with
    | num _ | clos _ _ | iter _ _ =>
      simp only [sourceStep,h]
      exact ⟨_,rfl⟩
    | joined fam i steps child => exact False.elim (openCallNonjoin f x.major r _ _ _ _ h)
  | ret a k =>
    cases k with
    | done => exact Or.inl ⟨a,rfl⟩
    | arg _ _ _ _ _ | fn _ _ _ _ => exact Or.inr ⟨_,rfl⟩
    | more total j f p r post k =>
      right
      by_cases h : j<total <;> simp [sourceStep,h]

theorem nativeDeterministic {n : Nat} {a b c : Aperture.Pure.Config}
    (h : NativeStep n a b) (g : NativeStep n a c) : b=c := by
  cases h <;> cases g <;> rfl

theorem vrelSymm {a b : Aperture.Pure.Value} (h : VRel a b) : VRel b a := by
  induction h with
  | free n => exact .free n
  | num n => exact .num n
  | iter _ ih => exact .iter ih
  | clos _ ih => exact .clos ih

theorem vrelTrans {a b c : Aperture.Pure.Value} (h : VRel a b) (g : VRel b c) : VRel a c := by
  induction h generalizing c with
  | free n => cases g; exact .free n
  | num n => cases g; exact .num n
  | iter _ ih => cases g with | iter h => exact .iter (ih h)
  | clos _ ih => cases g with | clos h => exact .clos (fun i hi => ih i hi (h i hi))

theorem krelSymm {a b : Aperture.Pure.Stack} (h : KRel a b) : KRel b a := by
  induction h with
  | done => exact .done
  | arg he _ ih => exact .arg (fun i hi => vrelSymm (he i hi)) ih
  | fn hf _ ih => exact .fn (vrelSymm hf) ih
  | more hf _ ih => exact .more (vrelSymm hf) ih

theorem krelTrans {a b c : Aperture.Pure.Stack} (h : KRel a b) (g : KRel b c) : KRel a c := by
  induction h generalizing c with
  | done => cases g; exact .done
  | arg he hk ih => cases g with | arg hg gk => exact .arg (fun i hi => vrelTrans (he i hi) (hg i hi)) (ih gk)
  | fn hf hk ih => cases g with | fn hg gk => exact .fn (vrelTrans hf hg) (ih gk)
  | more hf hk ih => cases g with | more hg gk => exact .more (vrelTrans hf hg) (ih gk)

theorem crelSymm {a b : Aperture.Pure.Config} (h : CRel a b) : CRel b a := by
  cases h with
  | eval he hk => exact .eval (fun i hi => vrelSymm (he i hi)) (krelSymm hk)
  | ret hv hk => exact .ret (vrelSymm hv) (krelSymm hk)
  | call hf hx hk => exact .call (vrelSymm hf) (vrelSymm hx) (krelSymm hk)

theorem crelTrans {a b c : Aperture.Pure.Config} (h : CRel a b) (g : CRel b c) : CRel a c := by
  cases h with
  | eval he hk => cases g with | eval hg gk => exact .eval (fun i hi => vrelTrans (he i hi) (hg i hi)) (krelTrans hk gk)
  | ret hv hk => cases g with | ret hg gk => exact .ret (vrelTrans hv hg) (krelTrans hk gk)
  | call hf hx hk => cases g with | call hg gy gk => exact .call (vrelTrans hf hg) (vrelTrans hx gy) (krelTrans hk gk)

theorem nativeStepLift {root : CostD} {s : Shadow} {n : Nat} {a b : Aperture.Pure.Config}
    (safe : s.safe root) (rel : CRel s.actual a) (h : NativeStep n a b) :
    ∃ t, sourceStep n s = some t ∧ CRel t.actual b := by
  obtain ⟨⟨ans,hs⟩⟩ | ⟨t,ht⟩ := shadowProgress safe n
  · subst s
    simp only [Shadow.actual,K.actual] at rel
    cases rel with
    | ret hv hk => cases hk; cases h
  · obtain ⟨b',hb',hr'⟩ := shadowStepNative ht
    obtain ⟨b'',hb'',hr''⟩ := nativeStepTransport hb' rel
    have eq := nativeDeterministic h hb''
    subst b''
    exact ⟨t,ht,crelTrans (crelSymm hr') hr''⟩

inductive NativeTrace (e : Aperture.Pure.S) : Aperture.Pure.Config → Prop where
  | start : NativeTrace e (Aperture.Pure.start e)
  | step {s t} (n : Nat) : NativeTrace e s → NativeStep n s t → NativeTrace e t

theorem nativeTraceLift {e : Aperture.Pure.S} (closed : width (emit e)=0)
    {a : Aperture.Pure.Config} (h : NativeTrace e a) :
    ∃ s, Trace e s ∧ CRel s.actual a := by
  induction h with
  | start => exact ⟨Shadow.start e,.start,crelRefl _⟩
  | step n hr h ih =>
    obtain ⟨s,hs,rel⟩ := ih
    obtain ⟨t,ht,rt⟩ := nativeStepLift (traceInvariant closed hs).1 rel h
    exact ⟨t,.step n hs ht,rt⟩

#print axioms shadowProgress
#print axioms nativeStepLift
#print axioms nativeTraceLift

theorem headsUnique {r s : Receipt} {f x : ExprD} {a b a' b' : Value}
    (h : heads r f x = some (a,b)) (g : heads s f x = some (a',b')) :
    r=s ∧ a=a' ∧ b=b' := by
  change ((verify r.left f).bind fun l => (verify r.right x).bind fun r => some (l,r)) = some (a,b) at h
  change ((verify s.left f).bind fun l => (verify s.right x).bind fun r => some (l,r)) = some (a',b') at g
  simp only [Option.bind_eq_some_iff,Option.some.injEq,Prod.mk.injEq] at h g
  obtain ⟨l,hl,z,hz,rfl,rfl⟩ := h
  obtain ⟨l',hl',z',hz',rfl,rfl⟩ := g
  obtain ⟨h1,h2⟩ := firstHeadUnique hl hl'
  obtain ⟨h3,h4⟩ := firstHeadUnique hz hz'
  exact ⟨by cases r; cases s; simp_all,h2,h4⟩

theorem nextUnique {c d e : CostD} {i : Nat} {r s : Receipt}
    (h : next c i r = some d) (g : next c i s = some e) :
    r=s ∧ d=e := by
  cases c with
  | call f x =>
    cases hr : heads r f x with
    | none => simp [next,hr] at h
    | some a =>
      cases hs : heads s f x with
      | none => simp [next,hs] at g
      | some b =>
        rcases a with ⟨fa,xa⟩
        rcases b with ⟨fb,xb⟩
        obtain ⟨rfl,_,_⟩ := headsUnique hr hs
        exact ⟨rfl,Option.some.inj (h.symm.trans g)⟩
  | one => simp [next] at h
  | root e' | eval _ _ | family _ _ =>
    have vr : r=emptyReceipt := by
      by_cases hn : r=emptyReceipt
      · exact hn
      · simp [next,Receipt.empty,hn] at h
    have vs : s=emptyReceipt := by
      by_cases hn : s=emptyReceipt
      · exact hn
      · simp [next,Receipt.empty,hn] at g
    subst r; subst s
    exact ⟨rfl,Option.some.inj (h.symm.trans g)⟩

theorem leafUnique {c : CostD} {r s : Receipt}
    (h : leaf c r = true) (g : leaf c s = true) : r=s := by
  cases c with
  | one =>
    simp only [leaf,Receipt.empty,decide_eq_true_eq] at h g
    exact h.trans g.symm
  | root _ | family _ _ => simp [leaf] at h
  | eval e env =>
    cases e <;> simp_all [leaf,Receipt.empty]
  | call f x =>
    cases e : heads r f x with
    | none => simp [leaf,e] at h
    | some a =>
      cases e' : heads s f x with
      | none => simp [leaf,e'] at g
      | some b =>
        rcases a with ⟨fa,xa⟩
        rcases b with ⟨fb,xb⟩
        exact (headsUnique e e').1

theorem checkedUnique {c : CostD} {p q : Prefix} {r s : Receipt}
    (h : check c p r = true) (g : check c q s = true)
    (eq : pathTags p=pathTags q) : p=q ∧ r=s := by
  induction p generalizing q c with
  | nil =>
    cases q with
    | nil => exact ⟨rfl,leafUnique h g⟩
    | cons t q => simp [pathTags] at eq
  | cons t p ih =>
    cases q with
    | nil => simp [pathTags] at eq
    | cons t' q =>
      rcases t with ⟨i,a⟩
      rcases t' with ⟨j,b⟩
      simp only [pathTags,List.map_cons,List.cons.injEq] at eq
      obtain ⟨rfl,eq⟩ := eq
      cases e : next c i a with
      | none => simp [check,e] at h
      | some d =>
        cases e' : next c i b with
        | none => simp [check,e'] at g
        | some d' =>
          obtain ⟨rfl,rfl⟩ := nextUnique e e'
          simp only [check,e] at h g
          obtain ⟨rfl,hr⟩ := ih h g eq
          exact ⟨rfl,hr⟩

#print axioms checkedUnique
end FiniteTrace.LazyMajorant
