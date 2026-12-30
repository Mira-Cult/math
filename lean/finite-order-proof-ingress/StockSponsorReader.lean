import StockSponsorMachineE
import GentzenQuietReaderFocus

/-!
**Search terms** · generated S launch | exact counted Reader spans |
deterministic E simulation | same actual call stack | zero-span debt |
source-owned prefix | all finite orders
-/

set_option autoImplicit false
set_option warningAsError true

namespace StockSponsor.Erase
open Aperture.Pure renaming extend → put
open Aperture.Pure.Oracle (E Data Env Job)
open Aperture.Descent (Stream)
open Aperture.Tier.RigidLazyCompiler (FocusSpan QuietCode)
open Aperture.Tier.GentzenTypedECompositional.OnlineQuote (Actual)
open Aperture.Tier.Source.AndIntro (pairBody openBoth)

open StockIndexedCutTree
open StockTheoryLeafEnvelope (Root)
open StockLazyShellLocal (Handle)
open StockLazyUnifiedCommand (Cmd)
open StockLazyUnifiedFront (Code ClosedBadStep SelectedReached)
open StockArithmeticTerminal (badRoof)
open StockIndexedUnifiedBadPrefix (Cursor)
open StockIndexedUnifiedDeterministic (one iterate oneMacro)
open StockLazyUnifiedAdminDebt (enters command)

variable {R : Root} {k : Nat} {F C : Frame}

open Aperture.Pure (S Config Value)
open Aperture.Pure.Oracle (compile)
open Aperture.Pure.Oracle.EagerPairIngress (Span)
open Aperture.Pure.Oracle.QuietReaderFocus (Atom Port Travel actualFocus Rep)
open Aperture.Pure.Online (zero)


/-- The same Reader convention as the rigid launch, here applied
to a new erasure with intersection-polymorphic formation. -/
def reader (hk : 1 < k) (u : Handle R k F) : S :=
  .app (.app (compile (program hk u)) zero) (.lam (.lam (.var 1)))

def initial (hk : 1 < k) (u : Handle R k F) : Config :=
  .eval (reader hk u) Value.free .done

def cache0 : Atom := .literal (.lam (.var 0)) Value.free
def accept0 : Atom := .literal (.lam (.var 1)) Value.free

/-- One endpoint on the *same* trace. E time, S time and budget
withdrawals are recorded separately. -/
structure Landing (hk : 1 < k) (u : Handle R k F) (s : Cursor R k) where
  job : Job
  linked : Linked (wallet hk s) job
  port : Port job
  cache : Atom
  accept : Atom
  sameCache : cache.value = cache0.value
  sameAccept : accept.value = accept0.value
  paid : Nat
  etime : Nat
  stime : Nat
  issued : Spends paid (launch hk u) (wallet hk s)
  prefixE : FocusSpan etime (.run (program hk u) Data.free) job
  prefixS : Span (initial hk u) stime (port.start cache accept .done)

variable {hk : 1 < k} {u : Handle R k F} {s t : Cursor R k}

def Landing.config (x : Landing hk u s) := x.port.start x.cache x.accept .done

def Landing.rating (x : Landing hk u s) : Certified :=
  ⟨mark hk s x.paid,spent ⟨certificate hk u⟩ x.issued⟩

theorem arrives (hk : 1 < k) (u : Handle R k F)
    (h : badRoof (bracket F) = true) :
    ∃ x : Landing hk u (start u h), x.paid = 0 := by
  let p := Port.run (program hk u) Data.free Value.free (quiet hk u) Rep.free
  have two : Span (initial hk u) 2 (p.start cache0 accept0 .done) :=
    .cons .app (.cons .app .nil)
  obtain ⟨n,j,e,link⟩ := launch_focus hk u h Data.free
  obtain ⟨w⟩ := actualFocus e p cache0 accept0 .done
  have pay : Spends 0 (launch hk u) (wallet hk (start u h)) := by
    change Spends 0 _ (price hk (StockLazyUnifiedFront.seed u))
    rw [seed_price]
    exact .nil _
  exact ⟨⟨j,link,w.target,w.cache,w.accept,w.sameCache,w.sameAccept,0,n,2+w.cost,
    pay,e,two.append w.actual⟩,rfl⟩

structure Window (x : Landing hk u s) (y : Landing hk u t) (r : Nat) : Prop where
  strict : Before y.rating x.rating
  funded : Spends r (wallet hk s) (wallet hk t)
  paid : y.paid = x.paid + r
  spans : ∃ i j, FocusSpan i x.job y.job ∧ Span x.config j y.config ∧
    y.etime = x.etime + i ∧ y.stime = x.stime + j ∧
    (0 < i → 0 < j) ∧ (i = 0 → quietDebt hk t < quietDebt hk s) ∧
    (j = 0 → quietDebt hk t < quietDebt hk s)

theorem advance (x : Landing hk u s) {r : Nat} (paid : Spends r (wallet hk s) (wallet hk t))
    (strict : Below (mark hk t (x.paid+r)) (mark hk s x.paid)) {n : Nat} {job : Job}
    (span : FocusSpan n x.job job) (link : Linked (wallet hk t) job)
    (decr : n = 0 → quietDebt hk t < quietDebt hk s) :
    ∃ y : Landing hk u t, Window x y r := by
  obtain ⟨w⟩ := actualFocus span x.port x.cache x.accept .done
  let y : Landing hk u t :=
    ⟨job,link,w.target,w.cache,w.accept,w.sameCache.trans x.sameCache,
      w.sameAccept.trans x.sameAccept,x.paid+r,x.etime+n,x.stime+w.cost,
      x.issued.trans paid,x.prefixE.comp span,x.prefixS.append w.actual⟩
  refine ⟨y,strict,paid,rfl,n,w.cost,span,w.actual,rfl,rfl,w.productive,decr,?_⟩
  intro z
  apply decr
  have productive := w.productive
  omega

/-- One actual closed step, including its separate finite debt if
erasure makes no forward progress. -/
theorem same_step (x : Landing hk u s) :
    let t := (one hk s).val
    ClosedBadStep hk s.cmd s.badHere t.cmd t.badHere ∧
    ∃ y : Landing hk u t, Window x y (charge s.cmd) := by
  obtain ⟨_,_,e,h,z⟩ := one_focus hk s x.linked
  exact ⟨(one hk s).property,advance x (one_spends hk s) (strict_one hk s x.paid) e h z⟩

/-- No restart at a macro boundary. The actual ports on both sides
include the physical stack and retain the outer cache and acceptor. -/
theorem same_macro (x : Landing hk u s) (entry : enters s.cmd)
    (root : SelectedReached hk s.cmd s.badHere) :
    ∃ (n : Nat) (t : Cursor R k) (y : Landing hk u t),
      oneMacro hk s = some (n+1,t) ∧ iterate hk s (n+1) = t ∧
      SelectedReached hk t.cmd t.badHere ∧ enters t.cmd ∧
      0 < total hk (n+1) s ∧ total hk (n+1) s ≤ 1+3*n ∧
      Window x y (total hk (n+1) s) := by
  obtain ⟨n,t,_,_,hit,path,rt,e,span,linked,less,pos,sz,w,lt⟩ :=
    macro_focus hk s entry root x.paid x.linked
  obtain ⟨y,win⟩ := advance x w lt span linked less
  exact ⟨n,t,y,hit,path,rt,e,pos,sz,win⟩

/-- Every requested prefix extends in place. Its payment and rating
agree with the original sequence defined without program semantics. -/
theorem actual_prefix (hk : 1 < k) (u : Handle R k F) (h : badRoof (bracket F) = true) (n : Nat) :
    ∃ x : Landing hk u (iterate hk (start u h) n),
      x.paid = total hk n (start u h) ∧ x.rating = descent hk u h n := by
  induction n with
  | zero =>
    obtain ⟨x,eq⟩ := arrives hk u h
    exact ⟨x,eq,Subtype.ext (congrArg (mark hk (start u h)) eq)⟩
  | succ n ih =>
    obtain ⟨x,eq,_⟩ := ih
    obtain ⟨y,w⟩ := (same_step x).2
    have paid : y.paid = total hk (n+1) (start u h) := by rw [w.paid,eq,total_succ]
    exact ⟨y,paid,Subtype.ext (congrArg (mark hk (iterate hk (start u h) (n+1))) paid)⟩

#print axioms arrives
#print axioms same_step
#print axioms same_macro
#print axioms actual_prefix

end StockSponsor.Erase
