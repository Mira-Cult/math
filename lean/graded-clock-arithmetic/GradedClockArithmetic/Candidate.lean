/-! Finite-depth arithmetic candidate closure; all predicates are built from
the supplied numerical state test, numerical atomic operations and number
quantification. No tree accessibility or set-of-predicates recursion occurs. -/
set_option autoImplicit false
set_option warningAsError true
namespace Aperture.Graded.ArrowFloor.Candidate

inductive Act (N : Type) where
  | launch
  | build (n l : N)
  | second (n l : N)
  | call (f : N)
  | transport (h : Nat) (r : Bool)
  | loop (n f : N)
  | observe
  | ask (f : N)

structure Ops (N : Type) where
  zero : N
  succ : N→N
  atom : N→N→Prop
  pool : N→N→Prop
  run : N→N→Prop
  push : Act N→N→N
  guard : Nat→Bool→N→N
  tag : N→N
  endM : N→Prop
  gateM : N→N→Prop
  gate : N→N
  dot : N
  nil : N
  cons : N→N→N
  clos : N→N→N
  num : N→N
  iter : N→N→N

variable {N : Type} (o : Ops N)

def Done (op : Act N) (x k : N) := o.run x (o.push op k)
def Ground (u : N) := o.endM u ∨ ∃ f, o.gateM u f ∧ ∀ x k, Done o (.ask f) x k
def Atoms (f : N) := ∀ u, o.atom f u→Ground o u
def Good (op : Act N) (x : N) (A : N→Prop) :=
  ∀ k, (∀ y, A y→o.run y k)→Done o op x k
def Safe : Nat→N→Prop
  | 0 => Atoms o
  | h+1 => fun f=>Atoms o f ∧ ∀ x,Safe h x→Good o (.call f) x (Safe h)
def Pool (d : Nat) (l : N) := ∀ y,o.pool l y→Safe o d y
def Builds (d : Nat) (n : N) :=
  ∀ l x, Pool o d l→Good o (.build n l) x (Safe o d)
def Loops (d : Nat) (n : N) :=
  ∀ f x, Safe o d f→Safe o d x→Good o (.loop n f) x (Safe o d)

def wrap (d : Nat) := o.guard d false

/- The two model-valued induction instances are specified separately:
the formulas `Builds` and `Loops`, not arbitrary semantic predicates. -/
structure Inductions (d : Nat) : Prop where
  build : Builds o d o.zero→(∀ n, Builds o d n→Builds o d (o.succ n))→∀ n,Builds o d n
  loop : Loops o d o.zero→(∀ n, Loops o d n→Loops o d (o.succ n))→∀ n,Loops o d n

structure Local (d : Nat) : Prop where
  atomGuard : ∀ h r f u,o.atom (o.guard h r f) u→o.atom f u
  offCall : ∀ r f x k,Done o (.call (o.guard 0 r f)) x k
  guardCall : ∀ h r f x k,
    Done o (.call f) (o.guard h (!r) x) (o.push (.transport h r) k)→
    Done o (.call (o.guard (h+1) r f)) x k
  transport : ∀ h r f k,o.run (o.guard h r f) k→Done o (.transport h r) f k
  tagAtom : ∀ u y,o.atom (o.tag u) y→y=u
  tagCall : ∀ u x k,Done o (.call (o.tag u)) x k
  nil : ∀ y,¬o.pool o.nil y
  cons : ∀ x l y,o.pool (o.cons x l) y→y=x ∨ o.pool l y
  buildZero : ∀ l x k,(∀ y,o.pool l y→o.run y k)→Done o (.build o.zero l) x k
  buildSucc : ∀ n l x k,
    (∀ y,o.pool l y→o.run y k)→o.run (wrap o d (o.clos n l)) k→
    Done o (.build n l) x (o.push (.second n l) k)→Done o (.build (o.succ n) l) x k
  closAtom : ∀ n l u,¬o.atom (o.clos n l) u
  closCall : ∀ n l x k,Done o (.build n (o.cons x l)) x k→Done o (.call (o.clos n l)) x k
  second : ∀ n l f k,
    Done o (.build n l) f (o.push (.call (wrap o d f)) k)→Done o (.second n l) f k
  loopZero : ∀ f x k,o.run x k→Done o (.loop o.zero f) x k
  loopSucc : ∀ n f x k,
    Done o (.call (wrap o d f)) x (o.push (.loop n f) k)→Done o (.loop (o.succ n) f) x k
  numAtom : ∀ n u,¬o.atom (o.num n) u
  numCall : ∀ n f k,o.run (wrap o d (o.iter n f)) k→Done o (.call (o.num n)) f k
  iterAtom : ∀ n f u,¬o.atom (o.iter n f) u
  iterCall : ∀ n f x k,Done o (.loop n f) x k→Done o (.call (o.iter n f)) x k
  dotAtom : ∀ u,o.atom o.dot u→o.endM u
  dotCall : ∀ f k,o.run (wrap o d (o.tag (o.gate f))) k→Done o (.call o.dot) f k
  gate : ∀ f,o.gateM (o.gate f) f
  observe : ∀ x k,(∀ u,o.atom (wrap o d x) u→
      o.endM u ∨ ∃ f,o.gateM u f ∧ Done o (.ask f) x k)→Done o .observe x k
  ask : ∀ f x k,
    (∀ n,Done o (.call (wrap o d f)) (wrap o d (o.num n)) (o.push .observe k))→
    Done o (.ask f) x k
  launch : ∀ k,(∀ n,Done o (.build n (o.cons (wrap o d o.dot) o.nil)) o.dot
    (o.push .observe k))→Done o .launch o.dot k

variable {o} {d : Nat}
theorem Safe.atoms {h : Nat} {f : N} (p : Safe o h f) : Atoms o f := by
  cases h with
  | zero=>exact p
  | succ=>exact p.1

theorem guard (L : Local o d) {h s t : Nat} {f : N} (r : Bool)
    (hs:h≤s) (ht:h≤t) (p:Safe o s f) : Safe o t (o.guard h r f) := by
  induction h generalizing s t f r with
  | zero=>
    have ha : Atoms o (o.guard 0 r f) := fun u hu=>p.atoms u (L.atomGuard 0 r f u hu)
    cases t with
    | zero=>exact ha
    | succ=>exact ⟨ha,fun x _ k _=>L.offCall r f x k⟩
  | succ h ih=>
    cases s with
    | zero=>omega
    | succ s=>
      cases t with
      | zero=>omega
      | succ t=>
        refine ⟨fun u hu=>p.atoms u (L.atomGuard (h+1) r f u hu),?_⟩
        intro x q k post
        apply L.guardCall
        exact p.2 _ (ih (s:=t) (t:=s) (!r) (by omega) (by omega) q) _ fun y hy=>
          L.transport h r y k (post _ (ih (s:=s) (t:=t) r (by omega) (by omega) hy))

theorem install (L : Local o d) {f : N} (p:Safe o (d+1) f):Safe o d (wrap o d f):=
  guard L false (by omega) (by omega) p
theorem inspect (L : Local o d) {f : N} (p:Safe o d f):Safe o (d+1) (wrap o d f):=
  guard L false (by omega) (by omega) p

theorem tagSafe (L:Local o d) {u:N} (q:Ground o u):Safe o d (wrap o d (o.tag u)):=by
  apply install L
  exact ⟨fun y hy=>(L.tagAtom u y hy).symm ▸ q,fun x _ k _=>L.tagCall u x k⟩

theorem poolCons (L:Local o d) {x l:N} (p:Pool o d l) (q:Safe o d x):Pool o d (o.cons x l):=by
  intro y hy
  rcases L.cons x l y hy with rfl|h
  · exact q
  · exact p y h

theorem builds (L:Local o d) (I:Inductions o d) : ∀ n,Builds o d n := by
  apply I.build
  · intro l x p k post
    exact L.buildZero l x k (fun y hy=>post y (p y hy))
  · intro n ih l x p k post
    refine L.buildSucc n l x k (fun y hy=>post y (p y hy)) ?_ ?_
    · apply post
      apply install L
      refine ⟨fun u hu=>(L.closAtom n l u hu).elim,?_⟩
      intro a qa j qpost
      exact L.closCall n l a j (ih (o.cons a l) a (poolCons L p qa) j qpost)
    · exact ih l x p _ fun f sf=>L.second n l f k
        (ih l f p _ fun a sa=>(inspect L sf).2 a sa k post)

theorem loops (L:Local o d) (I:Inductions o d):∀ n,Loops o d n:=by
  apply I.loop
  · intro f x _ q k post
    exact L.loopZero f x k (post x q)
  · intro n ih f x pf px k post
    exact L.loopSucc n f x k ((inspect L pf).2 x px _
      (fun y py=>ih f y pf py k post))

theorem numeral (L:Local o d) (I:Inductions o d) (n:N):Safe o d (wrap o d (o.num n)):=by
  apply install L
  refine ⟨fun u hu=>(L.numAtom n u hu).elim,?_⟩
  intro f pf k post
  apply L.numCall
  apply post
  apply install L
  refine ⟨fun u hu=>(L.iterAtom n f u hu).elim,?_⟩
  intro x px j after
  exact L.iterCall n f x j (loops L I n f x pf px j after)

theorem observe (L:Local o d) {x:N} (p:Safe o d x) (k:N):Done o .observe x k:=by
  apply L.observe
  intro u hu
  rcases (inspect L p).atoms u hu with e|⟨f,h,q⟩
  · exact .inl e
  · exact .inr ⟨f,h,q x k⟩

theorem dot (L:Local o d) (I:Inductions o d):Safe o d (wrap o d o.dot):=by
  apply install L
  refine ⟨fun u hu=>.inl (L.dotAtom u hu),?_⟩
  intro f pf k post
  apply L.dotCall
  apply post
  apply tagSafe L
  refine .inr ⟨f,L.gate f,?_⟩
  intro x j
  exact L.ask f x j fun n=>(inspect L pf).2 _ (numeral L I n) _
    (fun y py=>observe L py j)

theorem launch (L:Local o d) (I:Inductions o d) (k:N):Done o .launch o.dot k:=by
  apply L.launch
  intro n
  have p:Pool o d o.nil:=fun y hy=>(L.nil y hy).elim
  exact builds L I n _ _ (poolCons L p (dot L I)) _ (fun y py=>observe L py k)

#print axioms guard
#print axioms builds
#print axioms loops
#print axioms launch
end Aperture.Graded.ArrowFloor.Candidate
