import OperationalController.Physical.MotorTransfer
import SourceProofTransport.Sponsor.StockSponsorLaunch
/-! Actual source normalizer port semantics and scope credit algebra.
Original definitions and proof bodies from historical source, paired at
the shared semantic boundary. -/

/-!
**Search terms** · prepaid ambient returns | readback method |
suspended pair | interaction of neutrals | executable sponsorship |
both conjunction arms | ordinary cuts

A neutral positive projects and calls the observation method of its
consumer. A neutral negative behaves dually on a presented value. Both
are closed constants. In particular the opening of an impredicative
argument requires no traversal of its substituted formula to install
new neutral slots.

Each constructor below is a finite template in the existing Plan
language. The second component of a user or presented object is a
delayed computation, paid for when the immutable template is opened.
-/
set_option autoImplicit false
set_option warningAsError true

namespace StockSponsor.Live
open RichGentzen RichGentzen.Signed StockIndexedCutTree
open StockTheoryLeafEnvelope (Root)
open StockLazyShellLocal (Handle Leaf)
open StockLazyUnifiedFront
open StockLazyUnifiedCommand (Instr Cmd readyHead codeTransport)
open StockLazyUnifiedCell (Cell Env Kont)
open StockLazyLogicalPlan (routeIndices)
open StockIndexedCutTree.Full (ILine)

variable {R : Root} {k : Nat} {C F D : Frame}

open StockLazyUnifiedFront.ScopeCredit
open ScopedSem (Algebra Objects Stack eval visible padding selectedD)
open RichGentzen.Internal (Typed opened room)

def idle : Arg := .one .stop .unit

/-- A neutral calls the readback method of the actual opposite port. -/
def observe : Plan := .split (.use (.slot 1) .unit)
def reflectP : Arg := .one observe .unit
def reflectN : Arg := .pair reflectP idle

def freeP : V := .fn observe [.unit]
def freeN : V := .pair freeP stop
def base : Signed → V
  | .pos _ => freeP
  | .neg _ => freeN

def present : Plan := .split (.use (.slot 0) (.slot 2))
def giveTo : Plan := .split (.use (.slot 2) (.slot 0))

/-- Reify a positive operand at a negative assumption and conversely. -/
def askRight : Plan := .use (.slot 1) reflectN
def askLeft : Plan := .use reflectP (.slot 1)
def askBoth : Plan :=
  .both false (.use (.slot 1) reflectN) (.use (.slot 2) reflectN)
def askSplit : Plan := .use (.slot 1) (.pair reflectP reflectP)

def affirmA (p : Arg) : Arg := .pair (.one giveTo p) (.one askRight p)
def requestA (q : Arg) : Arg := .pair (.one present q) (.one askLeft q)
def presentA (x : Arg) : Arg := .one present x
def negativeA (q : Arg) : Arg := presentA (.pair q (.one askLeft q))
def splitA (f : Arg) : Arg := .pair (.one giveTo f) (.one askSplit f)
def pairA (p q : Arg) : Arg := presentA (.pair (.pair p q) (.two askBoth p q))
def familyA (f : Arg) : Arg := presentA (.pair f (.one askRight f))
def viaLine : Plan := .use (.slot 1) .unit
def lineA : Arg := presentA (.pair .unit idle)
def resumeA (j : Arg) : Arg := .pair (.one viaLine j) j
def endA : Arg := .pair idle idle

/-- The caller can hand us a neutral, or the value itself. The promised
return keeps the very same suspended positive operand in either case. -/
def transfer : Plan := .use (.slot 1) (affirmA (presentA (.slot 0)))
def reflectTransfer : Plan := .use (.slot 1) (affirmA reflectP)
def denyA (p : Arg) : Arg := .pair (.one transfer p) (.one reflectTransfer p)
def useDeny : Plan := .use (negativeA (.slot 0)) (.slot 1)
def useRequest : Plan := .use (.slot 1) (requestA (.slot 0))
def nextLine : Plan := .use (.slot 1) (resumeA (.slot 2))
def endLine : Plan := .use lineA (.slot 1)

/-- Closed representations at the exact mounted cells. -/
def offerV (x : V) := V.fn present [x]
def affirmV (p : V) := V.pair (.fn giveTo [p]) (.fn askRight [p])
def requestV (q : V) := V.pair (.fn present [q]) (.fn askLeft [q])
def negativeV (q : V) := offerV (.pair q (.fn askLeft [q]))
def splitV (f : V) := V.pair (.fn giveTo [f]) (.fn askSplit [f])
def pairV (p q : V) := offerV (.pair (.pair p q) (.fn askBoth [p,q]))
def familyV (f : V) := offerV (.pair f (.fn askRight [f]))
def lineV := offerV (.pair .unit stop)
def resumeV (j : V) := V.pair (.fn viaLine [j]) j
def endV := V.pair stop stop
def denyV (p : V) := V.pair (.fn transfer [p]) (.fn reflectTransfer [p])
def passV (p j : V) := V.fn nextLine [p,j]

/-- These are logical predicates, not a run-time dictionary. -/
def Based (X : Test) : Test := fun x =>
  ∃ a t, x = .pair a t ∧ X a ∧ Funded (.apply t .unit)

def Neg (X : Test) : Test := fun n =>
  ∃ f t, n = .pair f t ∧ (∀ x, Based X x → Funded (.apply f x)) ∧ Funded (.apply t .unit)

def Pos (X : Test) : Test := fun p => ∀ n, Neg X n → Funded (.apply p n)
def Times (X Y : Test) : Test := fun v =>
  ∃ p q, v = .pair p q ∧ Pos X p ∧ Pos Y q

def Every (k s : Nat) (G : ScopedSem.D Test s → Test) : Test :=
  fun f => ∀ d, OK k [] (ScopedSem.tag s d) (.obj s) → Pos (G d) f

def algebra (k : Nat) : Algebra Test where
  bot := ground
  eq := fun _ _ => ground
  not := Neg
  and := Times
  all := Every k
  atom := fun _ _ => ground

def port (k : Nat) (ρ : Scope) (a : E) : Test := (eval (algebra k) ρ padding a).2
def signed (k : Nat) (ρ : Scope) : Signed → Test
  | .pos a => Pos (port k ρ a)
  | .neg a => Neg (port k ρ a)

variable {X Y : Test} {p q v : V} {g : Store} {c : Plan}

theorem readyP (X : Test) : Pos X freeP := by
  rintro _ ⟨f,t,rfl,_,ok⟩
  exact Funded.fn (p:=observe) (g:=[.unit]) (x:=.pair f t) ok

theorem endSafe : Funded (.apply stop .unit) := Funded.fn .zero

theorem readyN (X : Test) : Neg X freeN := by
  refine ⟨freeP,stop,rfl,?_,endSafe⟩
  rintro _ ⟨a,t,rfl,_,ok⟩
  exact Funded.fn (p:=observe) (g:=[.unit]) (x:=.pair a t) ok

theorem offerP (h : Based X v) : Pos X (offerV v) := by
  rintro _ ⟨f,t,rfl,ok,_⟩
  exact Funded.fn (p:=present) (g:=[v]) (x:=.pair f t) (ok v h)

theorem affirmN (h : Pos X p) : Neg (Neg X) (affirmV p) := by
  refine ⟨_,_,rfl,?_,Funded.fn (h freeN (readyN X))⟩
  rintro _ ⟨q,t,rfl,ok,_⟩
  exact Funded.fn (p:=giveTo) (g:=[p]) (x:=.pair q t) (h _ ok)

theorem denyN (h : Pos (Neg X) p) : Neg X (denyV p) := by
  refine ⟨_,_,rfl,?_,Funded.fn (h _ (affirmN (readyP X)))⟩
  intro x ok
  exact Funded.fn (p:=transfer) (g:=[p]) (x:=x) (h _ (affirmN (offerP ok)))

theorem negativeP (h : Neg X q) : Pos (Neg X) (negativeV q) :=
  offerP ⟨q,_,rfl,h,Funded.fn (readyP X q h)⟩

theorem affirmP (h : Neg (Neg X) q) : Pos X (.fn useDeny [q]) :=
  fun _ ok => Funded.fn (negativeP ok q h)

theorem pairP (l : Pos X p) (r : Pos Y q) : Pos (Times X Y) (pairV p q) :=
  offerP ⟨.pair p q,_,rfl,⟨_,_,rfl,l,r⟩,Funded.fn
    (.both false (l freeN (readyN X)) (r freeN (readyN Y)))⟩

theorem splitN (cost : ∀ l r, Pos X l → Pos Y r → Funded (c.fill (l :: r :: g))) :
    Neg (Times X Y) (splitV (.fn (.split c) g)) := by
  have enter (l r : V) (hl : Pos X l) (hr : Pos Y r) :
      Funded (.apply (.fn (.split c) g) (.pair l r)) :=
    Funded.fn (p:=.split c) (g:=g) (x:=.pair l r) (cost l r hl hr)
  refine ⟨_,_,rfl,?_,Funded.fn (enter _ _ (readyP X) (readyP Y))⟩
  rintro _ ⟨_,t,rfl,⟨l,r,rfl,hl,hr⟩,_⟩
  exact Funded.fn (p:=giveTo) (g:=[.fn (.split c) g]) (x:=.pair (.pair l r) t)
    (enter _ _ hl hr)

#print axioms splitN
#print axioms pairP
#print axioms denyN

end StockSponsor.Live


/-!
**Search terms** · uniform neutral opening | family against neutral and
request | actual caller-selected D | four hereditary interfaces

Apply the support argument of StockSponsorScope to the new predicate
algebra. The full D still comes from the selected witness. The second
family obligation is new. A readback using the original generic
eigenobject must be funded before the first call.
-/
set_option autoImplicit false
set_option warningAsError true

namespace StockSponsor.Live
open RichGentzen RichGentzen.Signed StockIndexedCutTree
open StockTheoryLeafEnvelope (Root)
open StockLazyShellLocal (Handle Leaf)
open StockLazyUnifiedFront
open StockLazyUnifiedCommand (Instr Cmd readyHead codeTransport)
open StockLazyUnifiedCell (Cell Env Kont)
open StockLazyLogicalPlan (routeIndices)
open StockIndexedCutTree.Full (ILine)

variable {R : Root} {k : Nat} {C F D : Frame}

open StockLazyUnifiedFront.ScopeCredit
open ScopedSem (Algebra Objects Stack eval visible padding selectedD)
open RichGentzen.Internal (Typed opened room)

variable {ρ : Scope} {g : Store} {u : V} {a : E} {s n : Nat}
  {m : Signed} {r : Role}

structure Fits (k : Nat) (ρ : Scope) (F : Frame) (g : Store) : Prop where
  read : ∀ {r m}, (h : Read F r m) → signed k ρ m (get g h.slot)

theorem Fits.cons (w : Fits k ρ F g) (h : signed k ρ m u) :
    Fits k ρ (⟨r,m⟩ :: F) (u :: g) := by
  constructor
  rintro l t ⟨i,hit⟩
  cases i with
  | zero =>
    have e : (⟨r,m⟩ : Row) = ⟨l,t⟩ := Option.some.inj hit
    obtain ⟨rfl,rfl⟩ := Row.mk.inj e
    exact h
  | succ j => exact w.read (r:=l) (m:=t) ⟨j,hit⟩

theorem Fits.pull (w : Fits k ρ F g) (f : ThinMap F D) :
    Fits k ρ D ((routeIndices f).map (get g)) := by
  constructor
  intro l a h
  have e : get ((routeIndices f).map (get g)) h.slot = get g (reindexRead f h).slot := by
    unfold get
    rw [List.getElem?_map,reindexed_slot f h]
    rfl
  rw [e]
  exact w.read (reindexRead f h)

theorem oldEval (ρ : Scope) (k : Nat) (d : ScopedSem.D Test s) (ha : a.roof ≤ n) :
    port k (scopedOverride ρ s n d) a = port k ρ a := by
  unfold port
  apply congrArg Prod.snd
  apply ScopedSem.eval_agrees_on_support
  intro l i present
  have age : i < n := Nat.lt_of_lt_of_le (ScopedSem.roof_support present) ha
  have distinct : (s,n) ≠ (l,i) := fun e => Nat.ne_of_gt age (congrArg Prod.snd e)
  simp [scopedOverride,distinct]

theorem oldSigned (k : Nat) (ρ : Scope) {B : Br} (mem : m ∈ B)
    (hf : bound B ≤ n) (d : ScopedSem.D Test s) :
    signed k (scopedOverride ρ s n d) m = signed k ρ m := by
  have age := Nat.le_trans (Full.Graft.Env.Alpha.roof_of_mem mem) hf
  cases m <;> simp only [Full.Graft.Env.Alpha.signRoof] at age <;>
    simp only [signed,oldEval ρ k d age]

theorem Fits.inheritScope (w : Fits k ρ F g)
    (hf : bound (bracket F) ≤ n) (d : ScopedSem.D Test s) :
    Fits k (scopedOverride ρ s n d) F g := by
  constructor
  intro l a h
  rw [oldSigned k ρ h.mem hf d]
  exact w.read h

def Safe (k : Nat) (F : Frame) (b : Plan) : Prop :=
  typed k (bracket F) → ∀ (ρ : Scope), Typed k (visible ρ) →
    ∀ g, Fits k ρ F g → Funded (b.fill g)

/-- The family itself supplies a contract for *every* full admissible
parameter, using its own old capture. Only the new slot changes. -/
theorem oldFamily {b : Plan} {l : Role}
    (f : typed k (bracket F)) (sorts : Typed k (visible ρ)) (w : Fits k ρ F g)
    (read : Read F r (neg (.all s a))) (hf : bound (bracket F) ≤ n)
    (fresh : Safe k (⟨l,neg (E.plug (.p s n) 0 a)⟩::F) b) :
    port k ρ (.all s a) (.fn b g) := by
  have valid : OK k [] (.all s a) .fm := f _ read.mem
  cases valid with
  | all level body =>
    intro d ok q role
    have aOK : OK k [] (E.plug (.p s n) 0 a) .fm := opened body (.p level)
    have nr : Neg (port k (scopedOverride ρ s n d) (E.plug (.p s n) 0 a)) q := by
      unfold port
      rw [old_scope_parametric_open (algebra k) ρ padding sorts body (room read.mem hf) d ok]
      exact role
    apply Funded.fn
    exact fresh (typed_neg aOK f) _ (scoped_override_typed sorts d ok) _
      ((w.inheritScope hf d).cons nr)

theorem makeP {ρ : Scope} {g : Store} {a : E} {r : Role} {p : Plan}
    (f : typed k (bracket F)) (sorts : Typed k (visible ρ)) (w : Fits k ρ F g)
    (h : OK k [] a .fm) (l : Safe k (⟨r,neg a⟩::F) p) :
    Pos (port k ρ a) (.fn p g) :=
  fun _ hq => Funded.fn (l (typed_neg h f) _ sorts _ (w.cons hq))


theorem generic {b : Plan} {l : Role}
    (f : typed k (bracket F)) (sorts : Typed k (visible ρ)) (w : Fits k ρ F g)
    (read : Read F r (neg (.all s a))) (hf : bound (bracket F) ≤ n)
    (fresh : Safe k (⟨l,neg (E.plug (.p s n) 0 a)⟩::F) b) :
    Pos (port k ρ (.all s a)) (familyV (.fn b g)) := by
  have valid : OK k [] (.all s a) .fm := f _ read.mem
  cases valid with
  | all height body =>
    have poly := oldFamily f sorts w read hf fresh
    have openedBody := makeP f sorts w (opened body (.p (j:=n) height)) fresh
    exact offerP ⟨_,_,rfl,poly,Funded.fn (openedBody freeN (readyN _))⟩

abbrev matrix (k : Nat) (ρ : Scope) (s : Nat) (a : E) (d : ScopedSem.D Test s) :=
  (eval (algebra k) ρ (ScopedSem.push ⟨s,d⟩ padding) a).2

theorem requestN {q : V} {G : ScopedSem.D Test s → Test}
    (d : ScopedSem.D Test s) (typed : OK k [] (ScopedSem.tag s d) (.obj s))
    (h : Neg (G d) q) : Neg (Every k s G) (requestV q) := by
  refine ⟨_,_,rfl,?_,Funded.fn (readyP (G d) _ h)⟩
  rintro _ ⟨p,t,rfl,ok,_⟩
  exact Funded.fn (p:=present) (g:=[q]) (x:=.pair p t) (ok d typed _ h)

theorem select_actual {p : V} {t : E} (sorts : Typed k (visible ρ))
    (ha : OK k [s] a .fm) (ht : OK k [] t (.obj s))
    (h : Pos (port k ρ (.all s a)) p) :
    let packet := selectedD (M:=algebra k) (σ:=padding) sorts ht
    port k ρ (E.plug t 0 a) = matrix k ρ s a packet.value ∧
      Pos (port k ρ (E.plug t 0 a)) (.fn useRequest [p]) := by
  intro packet
  have he : port k ρ (E.plug t 0 a) = matrix k ρ s a packet.value := by
    unfold port matrix
    rw [ScopedSem.instanceAt sorts ha ht,packet.selected]
  rw [he]
  exact ⟨rfl,fun q ok => Funded.fn
    (h _ (requestN (G:=matrix k ρ s a) packet.value packet.typedValueTag ok))⟩

theorem lineP : Pos ground lineV := offerP ⟨_,_,rfl,rfl,endSafe⟩

theorem resumeN {j : V} (ok : Funded (.apply j .unit)) : Neg ground (resumeV j) :=
  ⟨_,_,rfl,fun _ _ => Funded.fn ok,ok⟩

theorem endN (X : Test) : Neg X endV :=
  ⟨_,_,rfl,fun _ _ => Funded.fn .zero,endSafe⟩

def seats (F : Frame) : Store := F.map fun x => base x.sign

theorem seated (k : Nat) (ρ : Scope) (F : Frame) : Fits k ρ F (seats F) := by
  constructor
  intro l m h
  have e : get (seats F) h.slot = base m := by
    unfold seats get
    rw [List.getElem?_map,h.hit]
    rfl
  rw [e]
  cases m with
  | pos => exact readyP _
  | neg => exact readyN _

#print axioms generic
#print axioms select_actual
#print axioms seated

end StockSponsor.Live
