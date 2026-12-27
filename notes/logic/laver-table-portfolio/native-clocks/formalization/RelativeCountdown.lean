import BoundedCountdown

namespace RelativeCountdown

/- One unary oracle, ordinary typed finite primitive recursion and
   composition. No minimization constructor, and no built-in comparator. -/
inductive RPR : Nat → Type where
  | zero (n : Nat) : RPR n
  | succ : RPR 1
  | oracle : RPR 1
  | proj {n : Nat} (i : Fin n) : RPR n
  | comp {n m : Nat} (f : RPR m) (args : Fin m→RPR n) : RPR n
  | prim {n : Nat} (base : RPR n) (step : RPR (n+2)) : RPR (n+1)

def consV {n : Nat} (a : Nat) (xs : Fin n→Nat) : Fin (n+1)→Nat :=
  fun i => if h : i.val=0 then a else xs ⟨i.val-1,by omega⟩

def tailV {n : Nat} (xs : Fin (n+1)→Nat) : Fin n→Nat :=
  fun i => xs ⟨i.val+1,by omega⟩

theorem tail_cons {n} (a : Nat) (xs : Fin n→Nat) : tailV (consV a xs)=xs := by
  funext i; simp [tailV,consV]

noncomputable def RPR.eval (q : Nat→Nat) {n : Nat} (f : RPR n) : (Fin n→Nat)→Nat :=
  RPR.rec (motive:=fun n _ => (Fin n→Nat)→Nat)
    (fun _ _ => 0)
    (fun xs => xs 0+1)
    (fun xs => q (xs 0))
    (fun i xs => xs i)
    (fun _ _ hf ha xs => hf (fun i => ha i xs))
    (fun _ _ hb hs xs =>
      Nat.rec (hb (tailV xs))
        (fun k v => hs (consV k (consV v (tailV xs)))) (xs 0))
    f

def v0 : Fin 0→Nat := Fin.elim0
def v1 (a : Nat) := consV a v0
def v2 (a b : Nat) := consV a (v1 b)
def v3 (a b c : Nat) := consV a (v2 b c)
def v4 (a b c d : Nat) := consV a (v3 b c d)

variable (q : Nat→Nat)

@[simp] theorem eval_base {n} (b : RPR n) (s : RPR (n+2)) (ps : Fin n→Nat) :
    RPR.eval q (.prim b s) (consV 0 ps)=RPR.eval q b ps := by
  change Nat.rec (motive := fun _ => Nat) (RPR.eval q b (tailV (consV 0 ps)))
    (fun k v => RPR.eval q s (consV k (consV v (tailV (consV 0 ps)))))
    ((consV 0 ps) 0)=_
  simp [tail_cons,consV]
  rfl

theorem eval_step {n} (b : RPR n) (s : RPR (n+2)) (k : Nat) (ps : Fin n→Nat) :
    RPR.eval q (.prim b s) (consV (k+1) ps)=
    RPR.eval q s (consV k (consV (RPR.eval q (.prim b s) (consV k ps)) ps)) := by
  change Nat.rec (motive := fun _ => Nat) (RPR.eval q b (tailV (consV (k+1) ps)))
    (fun k v => RPR.eval q s (consV k (consV v (tailV (consV (k+1) ps)))))
    ((consV (k+1) ps) 0)=_
  simp [tail_cons,consV]
  rfl

def one (n : Nat) : RPR n := .comp .succ (fun _ => .zero n)
def c1 {n} (f : RPR 1) (a : RPR n) : RPR n := .comp f (fun _ => a)
def c2 {n} (f : RPR 2) (a b : RPR n) : RPR n :=
  .comp f (fun i => if i.val=0 then a else b)
def c3 {n} (f : RPR 3) (a b c : RPR n) : RPR n :=
  .comp f (fun i => if i.val=0 then a else if i.val=1 then b else c)

@[simp] theorem eval_zero {n} (xs : Fin n→Nat) : RPR.eval q (.zero n) xs=0 := rfl
@[simp] theorem eval_one {n} (xs : Fin n→Nat) : RPR.eval q (one n) xs=1 := rfl
@[simp] theorem eval_proj {n} (i : Fin n) (xs : Fin n→Nat) :
    RPR.eval q (.proj i) xs=xs i := rfl
@[simp] theorem eval_c1 {n} (f : RPR 1) (a : RPR n) (xs : Fin n→Nat) :
    RPR.eval q (c1 f a) xs=RPR.eval q f (v1 (RPR.eval q a xs)) := by
  change RPR.eval q f (fun _ => RPR.eval q a xs)=_
  congr 1; funext i; have : i=0 := Fin.eq_of_val_eq (by omega); subst i; rfl
@[simp] theorem eval_c2 {n} (f : RPR 2) (a b : RPR n) (xs : Fin n→Nat) :
    RPR.eval q (c2 f a b) xs=RPR.eval q f (v2 (RPR.eval q a xs) (RPR.eval q b xs)) := by
  change RPR.eval q f (fun i => RPR.eval q (if i.val=0 then a else b) xs)=_
  congr 1; funext i; by_cases h : i.val=0
  · simp [h,v2,consV]
  · have h1 : i.val=1 := by omega
    simp [h1,v2,v1,consV]
@[simp] theorem eval_c3 {n} (f : RPR 3) (a b c : RPR n) (xs : Fin n→Nat) :
    RPR.eval q (c3 f a b c) xs=RPR.eval q f (v3 (RPR.eval q a xs) (RPR.eval q b xs) (RPR.eval q c xs)) := by
  change RPR.eval q f (fun i => RPR.eval q (if i.val=0 then a else if i.val=1 then b else c) xs)=_
  congr 1; funext i; by_cases h0 : i.val=0
  · simp [h0,v3,consV]
  · by_cases h1 : i.val=1
    · simp [h1,v3,v2,consV]
    · have h2 : i.val=2 := by omega
      simp [h2,v3,v2,v1,consV]

def pred : RPR 1 := .prim (.zero 0) (.proj 0)
def choose : RPR 3 := .prim (.proj 1) (.proj 2)
def notN : RPR 1 := .prim (one 0) (.zero 2)
def andN : RPR 2 := c3 choose (.proj 0) (.proj 1) (.zero 2)
def orN : RPR 2 := c3 choose (.proj 0) (one 2) (.proj 1)

@[simp] theorem eval_pred (a : Nat) : RPR.eval q pred (v1 a)=a-1 := by cases a <;> rfl
@[simp] theorem eval_choose (a b c : Nat) :
    RPR.eval q choose (v3 a b c)=if a=0 then c else b := by cases a <;> rfl
@[simp] theorem eval_not (a : Nat) :
    RPR.eval q notN (v1 a)=if a=0 then 1 else 0 := by cases a <;> rfl
@[simp] theorem eval_and (a b : Nat) :
    RPR.eval q andN (v2 a b)=if a=0 then 0 else b := by
  simp [andN,v2,v1,consV]
@[simp] theorem eval_or (a b : Nat) :
    RPR.eval q orN (v2 a b)=if a=0 then b else 1 := by
  simp [orN,v2,v1,consV]
@[simp] theorem eval_succ (a : Nat) : RPR.eval q .succ (v1 a)=a+1 := rfl

def strictCode (leC : RPR 2) : RPR 2 :=
  c2 andN leC (c1 notN (c2 leC (.proj 1) (.proj 0)))

def goodCode (validC : RPR 1) (leC : RPR 2) : RPR 2 :=
  c2 andN (c1 validC (.proj 0))
    (c2 orN (c1 notN (.proj 1))
      (c2 (strictCode leC) (.proj 0) (c1 pred (.proj 1))))

def scanStep (validC : RPR 1) (leC : RPR 2) : RPR 3 :=
  c3 choose
    (c2 andN (c2 (goodCode validC leC) (.proj 0) (.proj 2))
      (c2 orN (c1 notN (.proj 1))
        (c2 (strictCode leC) (c1 pred (.proj 1)) (.proj 0))))
    (c1 .succ (.proj 0)) (.proj 1)

def scan (validC : RPR 1) (leC : RPR 2) : RPR 2 :=
  .prim (.zero 1) (scanStep validC leC)

def encode : Option Nat→Nat
  | none => 0
  | some a => a+1

def bit (b : Bool) : Nat := if b then 1 else 0
def allowed (C : BoundedCountdown.Codes) (curr k : Nat) : Bool :=
  if curr=0 then C.valid k else BoundedCountdown.eligible C (curr-1) k

structure Pins (q : Nat→Nat) (C : BoundedCountdown.Codes) (V : RPR 1) (L : RPR 2) : Prop where
  valid : ∀ a, RPR.eval q V (v1 a)=bit (C.valid a)
  le : ∀ a b, RPR.eval q L (v2 a b)=bit (C.le a b)

variable {C : BoundedCountdown.Codes} {V : RPR 1} {L : RPR 2}
variable (P : Pins q C V L)
include P

theorem strict_eval (a b : Nat) :
    RPR.eval q (strictCode L) (v2 a b)=bit (BoundedCountdown.lt C a b) := by
  simp only [strictCode,eval_c2,eval_c1,eval_proj]
  change RPR.eval q andN (v2 (RPR.eval q L (v2 a b))
    (RPR.eval q notN (v1 (RPR.eval q L (v2 b a)))))=_
  rw [P.le,P.le,eval_not,eval_and]
  cases h : C.le a b <;> cases k : C.le b a <;> simp [bit,BoundedCountdown.lt,h,k]

theorem good_eval (k curr : Nat) :
    RPR.eval q (goodCode V L) (v2 k curr)=bit (allowed C curr k) := by
  simp only [goodCode,eval_c2,eval_c1,eval_proj]
  change RPR.eval q andN (v2 (RPR.eval q V (v1 k))
    (RPR.eval q orN (v2 (RPR.eval q notN (v1 curr))
      (RPR.eval q (strictCode L) (v2 k (RPR.eval q pred (v1 curr)))))))=_
  rw [P.valid,eval_not,eval_pred,strict_eval q P,eval_or,eval_and]
  by_cases hc : curr=0 <;> cases h : C.valid k <;>
    cases j : BoundedCountdown.lt C k (curr-1) <;> simp [bit,allowed,BoundedCountdown.eligible,h,j,hc]

theorem step_eval (k old curr : Nat) :
    RPR.eval q (scanStep V L) (v3 k old curr)=
      if allowed C curr k && (old=0 || BoundedCountdown.lt C (old-1) k) then k+1 else old := by
  simp only [scanStep,eval_c3,eval_c2,eval_c1,eval_proj]
  change RPR.eval q choose (v3
    (RPR.eval q andN (v2 (RPR.eval q (goodCode V L) (v2 k curr))
      (RPR.eval q orN (v2 (RPR.eval q notN (v1 old))
        (RPR.eval q (strictCode L) (v2 (RPR.eval q pred (v1 old)) k))))))
    (RPR.eval q .succ (v1 k)) old)=_
  rw [good_eval q P,eval_not,eval_pred,strict_eval q P,eval_or,eval_and,eval_succ,eval_choose]
  by_cases h : old=0 <;> cases ha : allowed C curr k <;>
    cases hb : BoundedCountdown.lt C (old-1) k <;> simp_all [bit]

theorem scan_eval (curr n : Nat) :
    RPR.eval q (scan V L) (v2 (n+1) curr)=
      encode (BoundedCountdown.select C (allowed C curr) n) := by
  induction n with
  | zero =>
    change RPR.eval q (.prim (.zero 1) (scanStep V L)) (consV (0+1) (v1 curr))=_
    rw [eval_step,eval_base,eval_zero]
    change RPR.eval q (scanStep V L) (v3 0 0 curr)=_
    rw [step_eval q P]
    cases h : allowed C curr 0 <;> simp [BoundedCountdown.select,h,encode]
  | succ n ih =>
    change RPR.eval q (.prim (.zero 1) (scanStep V L)) (consV ((n+1)+1) (v1 curr))=_
    rw [eval_step]
    change RPR.eval q (scanStep V L) (v3 (n+1) (RPR.eval q (scan V L) (v2 (n+1) curr)) curr)=_
    rw [ih,step_eval q P]
    cases h : BoundedCountdown.select C (allowed C curr) n <;>
      cases hk : allowed C curr (n+1) <;>
      simp [BoundedCountdown.select,h,hk,encode]
    all_goals split <;> rfl

def runInit (V : RPR 1) (L : RPR 2) : RPR 1 :=
  c2 (scan V L) (c1 .succ (.proj 0)) (.zero 1)

def runStep (V : RPR 1) (L H : RPR 2) : RPR 3 :=
  c3 choose (.proj 1)
    (c2 (scan V L) (c1 .succ (c2 H (.proj 2) (.proj 0))) (.proj 1))
    (.zero 3)

def runCode (V : RPR 1) (L H : RPR 2) : RPR 2 :=
  .prim (runInit V L) (runStep V L H)

def streamCode (V : RPR 1) (L H : RPR 2) : RPR 2 :=
  c1 pred (runCode V L H)

variable {height : Nat→Nat→Nat} {H : RPR 2}
variable (hp : ∀ n i, RPR.eval q H (v2 n i)=height n i)
include hp

theorem run_eval (n i : Nat) :
    RPR.eval q (runCode V L H) (v2 i n)=encode (BoundedCountdown.run C height n i) := by
  induction i with
  | zero =>
    change RPR.eval q (.prim (runInit V L) (runStep V L H)) (consV 0 (v1 n))=_
    rw [eval_base]
    simp only [runInit,eval_c2,eval_c1,eval_proj,eval_zero,
      BoundedCountdown.run,BoundedCountdown.initial]
    change RPR.eval q (scan V L) (v2 (n+1) 0)=_
    rw [scan_eval q P]
    rfl
  | succ i ih =>
    change RPR.eval q (.prim (runInit V L) (runStep V L H)) (consV (i+1) (v1 n))=_
    rw [eval_step]
    change RPR.eval q (runStep V L H) (v3 i (RPR.eval q (runCode V L H) (v2 i n)) n)=_
    rw [ih]
    simp only [runStep,eval_c3,eval_c2,eval_c1,eval_proj,eval_zero]
    change RPR.eval q choose (v3 (encode (BoundedCountdown.run C height n i))
      (RPR.eval q (scan V L) (v2 (RPR.eval q H (v2 n i)+1)
        (encode (BoundedCountdown.run C height n i)))) 0)=_
    rw [hp,eval_choose]
    cases h : BoundedCountdown.run C height n i with
    | none => simp [encode,BoundedCountdown.run,h]
    | some a =>
      simp only [encode,Nat.add_one_ne_zero,if_false,BoundedCountdown.run,h,Option.bind_some]
      rw [scan_eval q P]
      have he : allowed C (a+1)=BoundedCountdown.eligible C a := by
        funext k; simp [allowed]
      rw [he]
      rfl

theorem stream_eval (n i : Nat) :
    RPR.eval q (streamCode V L H) (v2 i n)=BoundedCountdown.Stream C height n i := by
  rw [streamCode,eval_c1,eval_pred,run_eval q P hp]
  cases h : BoundedCountdown.run C height n i <;> simp [encode,BoundedCountdown.Stream,h]

def const (arity : Nat) : Nat → RPR arity
  | 0 => .zero arity
  | n+1 => c1 .succ (const arity n)

omit P hp in
@[simp] theorem eval_const {arity} (n : Nat) (xs : Fin arity→Nat) :
    RPR.eval q (const arity n) xs=n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [const,ih]

def PRStream (q : Nat→Nat) (f : Nat→Nat) : Prop :=
  ∃ t : RPR 1, ∀ i, RPR.eval q t (v1 i)=f i

theorem stream_admitted (n : Nat) : PRStream q (BoundedCountdown.Stream C height n) := by
  refine ⟨c2 (streamCode V L H) (.proj 0) (const 1 n),?_⟩
  intro i
  rw [eval_c2,eval_proj,eval_const]
  exact stream_eval q P hp n i

/- All actual controller terms are now admitted in the genuine
   relative-PR syntax. Only coverage by the growth bound remains
   a mathematical premise; no unproved PR majorant is assumed. -/
theorem universal_halt_iff_relative
    (covers : ∀ f, PRStream q f → BoundedCountdown.Desc C f →
      ∃ n, (∃ a, a≤n ∧ C.valid a=true ∧ C.le (f 0) a=true) ∧
        ∀ i, f (i+1)≤height n i) :
    (∀ n, BoundedCountdown.Halt C height n) ↔
      ∀ f, PRStream q f → ¬ BoundedCountdown.Desc C f :=
  BoundedCountdown.universal_halt_iff C height (PRStream q)
    ⟨stream_admitted q P hp,covers⟩

def subRev : RPR 2 := .prim (.proj 0) (c1 pred (.proj 1))
def leCode : RPR 2 := c1 notN (c2 subRev (.proj 1) (.proj 0))

omit P hp in
theorem subRev_eval (b a : Nat) : RPR.eval q subRev (v2 b a)=a-b := by
  induction b with
  | zero => rfl
  | succ b ih =>
    change RPR.eval q pred (v1 (RPR.eval q subRev (v2 b a)))=_
    rw [eval_pred,ih]
    omega

omit P hp in
theorem leCode_eval (a b : Nat) : RPR.eval q leCode (v2 a b)=bit (decide (a≤b)) := by
  simp only [leCode,eval_c1,eval_c2,eval_proj]
  change RPR.eval q notN (v1 (RPR.eval q subRev (v2 b a)))=_
  rw [subRev_eval,eval_not]
  by_cases h : a≤b
  · simp [bit,h]
  · simp [bit,h,show a-b≠0 by omega]

def demoCodes : BoundedCountdown.Codes where
  valid := fun i => i != 1
  le := fun a b => decide (a≤b)
  total := by intro a b _ _; simp; omega
  trans := by intro a b c _ _ _ h k; simp_all; omega

def demoOracle (i : Nat) := bit (demoCodes.valid i)
def demoHeight : RPR 2 := .proj 0

omit P hp in
theorem demoPins : Pins demoOracle demoCodes .oracle leCode :=
  ⟨fun _ => rfl,leCode_eval demoOracle⟩

/- Definitional reduction on a genuinely used oracle, invalid code 1,
   sticky halt. These are not numerical experiments. -/
example : RPR.eval demoOracle (runCode .oracle leCode demoHeight) (v2 0 3)=4 := by rfl
example : RPR.eval demoOracle (runCode .oracle leCode demoHeight) (v2 1 3)=3 := by rfl
example : RPR.eval demoOracle (runCode .oracle leCode demoHeight) (v2 2 3)=1 := by rfl
example : RPR.eval demoOracle (runCode .oracle leCode demoHeight) (v2 3 3)=0 := by rfl
example : RPR.eval demoOracle (runCode .oracle leCode demoHeight) (v2 4 3)=0 := by rfl

#print axioms stream_admitted
#print axioms universal_halt_iff_relative
#print axioms demoPins
#print axioms strict_eval
#print axioms good_eval
#print axioms step_eval
#print axioms run_eval
#print axioms stream_eval
#print axioms scan_eval
end RelativeCountdown
