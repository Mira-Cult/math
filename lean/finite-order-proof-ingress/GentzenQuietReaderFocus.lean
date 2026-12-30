import GentzenEagerLocalSchedule
import StockLazyUnifiedRigidQuiet
import StockLazyUnifiedRigidFocusSpan
import GentzenRigidBadSourceQuote

set_option warningAsError true

namespace Aperture.Pure.Oracle.QuietReaderFocus
open Aperture.Pure
open EagerPairIngress (QuietStep Span Inlet)
open EagerPairIngress.Inlet (tailK relayBody)
open EagerLocalSchedule (directCall)
open Aperture.Tier.RigidLazyCompiler (QuietCode)

inductive Atom where
  | read (i : Nat) (scope : Locals)
  | literal (m : S) (scope : Locals)

namespace Atom

def term : Atom → S
  | .read i _ => .var i
  | .literal m _ => .lam m

def scope : Atom → Locals
  | .read _ ρ | .literal _ ρ => ρ

def value : Atom → Value
  | .read i ρ => ρ i
  | .literal m ρ => .clos m ρ

def push (x : Atom) (k : Stack) : Stack := .arg x.term x.scope k

theorem fetch (x : Atom) (k : Stack) :
    QuietStep (.eval x.term x.scope k) (.ret x.value k) := by
  cases x with
  | read => exact .var
  | literal => exact .lam
end Atom

def Returns (f v : Value) : Prop :=
  ∀ (τ : Value) (accept : Atom) (k : Stack),
    ∃ a : Atom, ∃ n : Nat, a.value = τ ∧
      Span (.call f τ (accept.push k)) n (.call accept.value v (a.push k))

def Builds (m : S) (ρ : Locals) (f : Value) : Prop :=
  ∀ k : Stack, ∃ n : Nat, Span (.eval m ρ k) n (.ret f k)

def pureClosure (v : Value) (ρ : Locals) : Value := .clos (.lam tailK) (extend v ρ)

theorem buildPure (a : Atom) (ρ : Locals) :
    Builds (.app pureK a.term) ρ
      (pureClosure (match a with | .read i _ => ρ i | .literal b _ => .clos b ρ) ρ) := by
  intro k
  cases a with
  | read =>
    exact ⟨7,.cons .app (.cons .lam (.cons .arg (.cons .var
      (.cons .fn (.cons .beta (.cons .lam .nil))))))⟩
  | literal =>
    exact ⟨7,.cons .app (.cons .lam (.cons .arg (.cons .lam
      (.cons .fn (.cons .beta (.cons .lam .nil))))))⟩

theorem pureReturns (v : Value) (ρ : Locals) : Returns (pureClosure v ρ) v := by
  intro τ a k
  let final := extend a.value (extend τ (extend v ρ))
  refine ⟨.read 1 final,12,rfl,?_⟩
  exact .cons .beta <| .cons .lam <| .cons .arg <| .cons (a.fetch _) <|
    .cons .fn <| .cons .beta <| .cons .app <| .cons .app <| .cons .var <|
    .cons .arg <| .cons .var <| .cons .fn <| .nil

def bindBody : S := .app (.app (.var 3) (.var 1)) (.lam (.lam relayBody))

def bindPick (b : S) (ρ : Locals) (k : Stack) : Stack :=
  .fn (.clos (.lam (.lam (.lam bindBody))) ρ) (.arg (.lam b) ρ k)

def bindReader (f : Value) (b : S) (ρ : Locals) : Value :=
  .clos (.lam bindBody) (extend (.clos b ρ) (extend f ρ))

theorem bindFirst (p b : S) (ρ : Locals) (k : Stack) :
    Span (.eval (seq p (.lam b)) ρ k) 4 (.eval p ρ (bindPick b ρ k)) :=
  .cons .app (.cons .app (.cons .lam (.cons .arg .nil)))

theorem bindWrap (f : Value) (b : S) (ρ : Locals) (k : Stack) :
    Span (.ret f (bindPick b ρ k)) 8 (.ret (bindReader f b ρ) k) :=
  .cons .fn <| .cons .beta <| .cons .lam <| .cons .arg <| .cons .lam <|
    .cons .fn <| .cons .beta <| .cons .lam <| .nil

theorem buildBind {f : Value} {p b : S} {ρ : Locals} (hp : Builds p ρ f) :
    Builds (seq p (.lam b)) ρ (bindReader f b ρ) := by
  intro k
  obtain ⟨n,h⟩ := hp (bindPick b ρ k)
  exact ⟨4+n+8,((bindFirst p b ρ k).append h).append (bindWrap f b ρ k)⟩

def beforeRelay (f : Value) (b : S) (ρ : Locals) (τ : Value) (a : Atom) : Locals :=
  extend a.value (extend τ (extend (.clos b ρ) (extend f ρ)))

def relay (f : Value) (b : S) (ρ : Locals) (τ : Value) (a : Atom) : Atom :=
  .literal (.lam relayBody) (beforeRelay f b ρ τ a)

theorem openBindReader (f : Value) (b : S) (ρ : Locals) (τ : Value) (a : Atom) (k : Stack) :
    Span (.call (bindReader f b ρ) τ (a.push k)) 12 (.call f τ ((relay f b ρ τ a).push k)) :=
  .cons .beta <| .cons .lam <| .cons .arg <| .cons (a.fetch _) <|
    .cons .fn <| .cons .beta <| .cons .app <| .cons .app <| .cons .var <|
    .cons .arg <| .cons .var <| .cons .fn <| .nil

def resumed (f : Value) (b : S) (ρ : Locals) (v τ : Value) (a : Atom) : Locals :=
  extend τ (extend v (beforeRelay f b ρ τ a))

def resumeCache (f : Value) (b : S) (ρ : Locals) (v τ : Value) (a : Atom) : Atom :=
  .read 0 (resumed f b ρ v τ a)

def resumeAccept (f : Value) (b : S) (ρ : Locals) (v τ : Value) (a : Atom) : Atom :=
  .read 2 (resumed f b ρ v τ a)

theorem actualResume (f : Value) (b : S) (ρ : Locals) (v τ : Value) (a c : Atom)
    (same : c.value = τ) (k : Stack) :
    Span (.call (relay f b ρ τ a).value v (c.push k)) 14
      (.eval b (extend v ρ)
        ((resumeCache f b ρ v τ a).push ((resumeAccept f b ρ v τ a).push k))) := by
  subst τ
  exact .cons .beta <| .cons .lam <| .cons .arg <| .cons (c.fetch _) <|
    .cons .fn <| .cons .beta <| .cons .app <| .cons .app <| .cons .app <|
    .cons .var <| .cons .arg <| .cons .var <| .cons .fn <| .cons .beta <| .nil

theorem startReader (f : Value) (c a : Atom) (k : Stack) :
    Span (.ret f (c.push (a.push k))) 3 (.call f c.value (a.push k)) :=
  .cons .arg (.cons (c.fetch _) (.cons .fn .nil))

theorem bindFocus {p b : S} {ρ : Locals} {f v : Value}
    (made : Builds p ρ f) (run : Returns f v) (c a : Atom) (k : Stack) :
    ∃ h : Nat, 0 < h ∧ Span (.eval (seq p (.lam b)) ρ (c.push (a.push k))) h
      (.eval b (extend v ρ) ((resumeCache f b ρ v c.value a).push
        ((resumeAccept f b ρ v c.value a).push k))) := by
  obtain ⟨h1,d1⟩ := (buildBind (b:=b) made) (c.push (a.push k))
  have d2 := startReader (bindReader f b ρ) c a k
  have d3 := openBindReader f b ρ c.value a k
  obtain ⟨cv,h2,actualCache,d4⟩ := run c.value (relay f b ρ c.value a) k
  have d5 := actualResume f b ρ v c.value a cv actualCache k
  exact ⟨h1+3+12+h2+14,by omega, (((d1.append d2).append d3).append d4).append d5⟩

theorem bindReturns {b : S} {ρ : Locals} {f v w : Value}
    (run : Returns f v) {g : Value}
    (madeB : Builds b (extend v ρ) g) (runB : Returns g w) :
    Returns (bindReader f b ρ) w := by
  intro τ a k
  have d1 := openBindReader f b ρ τ a k
  obtain ⟨cv,h1,cache,d2⟩ := run τ (relay f b ρ τ a) k
  have d3 := actualResume f b ρ v τ a cv cache k
  let c := resumeCache f b ρ v τ a
  let a' := resumeAccept f b ρ v τ a
  obtain ⟨h2,d4⟩ := madeB (c.push (a'.push k))
  have d5 := startReader g c a' k
  obtain ⟨out,h3,cache',d6⟩ := runB τ a' k
  exact ⟨out,12+h1+14+h2+3+h3,cache',
    (((((d1.append d2).append d3).append d4).append d5).append d6)⟩

#print axioms bindFocus
#print axioms bindReturns

open Aperture.Tier.GentzenTypedECompositional.OnlineQuote (Actual)

inductive Rep : Data → Value → Prop where
  | free (i : Nat) : Rep (.free i) (.free i)
  | zero (σ : Locals) : Rep (.num 0) (.clos (.lam (.var 0)) σ)
  | clos {m : E} {ρ : Env} {σ : Locals} :
      QuietCode m → (∀ i, Rep (ρ i) (σ i)) → Rep (.clos m ρ) (.clos (compile m) σ)

abbrev Aligned (ρ : Env) (σ : Locals) := ∀ i, Rep (ρ i) (σ i)

theorem Aligned.push {ρ : Env} {σ : Locals} (old : Aligned ρ σ)
    {x : Data} {v : Value} (arg : Rep x v) :
    Aligned (extend x ρ) (extend v σ)
  | 0 => arg
  | i+1 => old i

def Returned (start : Stack → Config) (x : Data) : Prop :=
  ∃ v f : Value, Rep x v ∧ (∀ k : Stack, ∃ n, Span (start k) n (.ret f k)) ∧ Returns f v

def Sim (job : Job) (x : Data) : Prop :=
  match job with
  | .run m ρ => QuietCode m → ∀ σ, Aligned ρ σ → Returned (.eval (compile m) σ) x
  | .invoke f a => ∀ g v : Value, Rep f g → Rep a v → Returned (.call g v) x
  | .iter .. | .advance .. => True

theorem actualReturn {g job x tape} (h : Actual g job x tape) : Sim job x := by
  induction h with
  | @ret i ρ =>
    intro _ σ fits
    exact ⟨σ i, pureClosure (σ i) σ, fits i, buildPure (.read i σ) σ, pureReturns _ _⟩
  | @lam b ρ =>
    intro admissible σ fits
    cases admissible with
    | lam q =>
      exact ⟨.clos (compile b) σ, pureClosure (.clos (compile b) σ) σ,
        .clos q fits, buildPure (.literal (compile b) σ) σ, pureReturns _ _⟩
  | zero =>
    intro _ σ _
    exact ⟨.clos (.lam (.var 0)) σ, pureClosure (.clos (.lam (.var 0)) σ) σ,
      .zero σ, buildPure (.literal (.lam (.var 0)) σ) σ, pureReturns _ _⟩
  | succ _ =>
    intro q
    cases q
  | call d ih =>
    intro _ σ fits
    obtain ⟨v,f,r,made,run⟩ := ih _ _ (fits _) (fits _)
    refine ⟨v,f,r,?_,run⟩
    intro k
    obtain ⟨n,s⟩ := made k
    exact ⟨5+n,(directCall σ _ _ k).append s⟩
  | beta d ih =>
    intro f v rf rv
    cases rf with
    | clos q fits =>
      obtain ⟨w,f,r,made,run⟩ := ih q _ (Aligned.push fits rv)
      refine ⟨w,f,r,?_,run⟩
      intro k
      obtain ⟨n,s⟩ := made k
      exact ⟨1+n,(Span.cons QuietStep.beta Span.nil).append s⟩
  | bind d e ih jh =>
    intro admissible σ fits
    cases admissible with
    | bind q1 q2 =>
      obtain ⟨v,f,r,made,run⟩ := ih q1 σ fits
      obtain ⟨w,g,r',made',run'⟩ := jh q2 (extend v σ) (Aligned.push fits r)
      exact ⟨w,bindReader f _ σ,r',buildBind made,bindReturns run made' run'⟩
  | read =>
    intro f v rf
    cases rf
  | base | step | advance => trivial
  | recN _ _ _ =>
    intro q
    cases q

#print axioms actualReturn


open Aperture.Descent (Stream)

inductive Port : Job → Type where
  | run (m : E) (ρ : Env) (σ : Locals) :
      QuietCode m → Aligned ρ σ → Port (.run m ρ)
  | invoke (f x : Data) (g v : Value) :
      Rep f g → Rep x v → Port (.invoke f x)

def Port.start {j : Job} (p : Port j) (c a : Atom) (k : Stack) : Config :=
  match p with
  | .run m _ σ .. => .eval (compile m) σ (c.push (a.push k))
  | .invoke _ _ f v .. => .call f v (c.push (a.push k))

structure Travel {p q : Job} (s : Port p) (c a : Atom) (k : Stack) (paid : Nat) where
  target : Port q
  cache : Atom
  accept : Atom
  sameCache : cache.value = c.value
  sameAccept : accept.value = a.value
  cost : Nat
  productive : 0 < paid → 0 < cost
  actual : Span (s.start c a k) cost (target.start cache accept k)

theorem callFocus {ρ : Env} {i j : Nat} (p : Port (.run (.call i j) ρ))
    (c a : Atom) (k : Stack) :
    Nonempty (Travel (q:=.invoke (ρ i) (ρ j)) p c a k 1) := by
  cases p with
  | run _ _ σ _ fit =>
    exact ⟨⟨.invoke _ _ _ _ (fit i) (fit j),c,a,rfl,rfl,5,
      fun _ => by decide,directCall σ i j (c.push (a.push k))⟩⟩

theorem betaFocus {m : E} {ρ : Env} {x : Data} (p : Port (.invoke (.clos m ρ) x))
    (c a : Atom) (k : Stack) :
    Nonempty (Travel (q:=.run m (extend x ρ)) p c a k 1) := by
  cases p with
  | invoke _ _ _ v rp rv =>
    cases rp with
    | clos quiet cap =>
      exact ⟨⟨.run _ _ _ quiet (Aligned.push cap rv),c,a,rfl,rfl,1,
        id,.cons .beta .nil⟩⟩

theorem finishedLeft {g : Stream} {m b : E} {ρ : Env} {x : Data} {tape}
    (left : Actual g (.run m ρ) x tape) (p : Port (.run (.bind m b) ρ))
    (c a : Atom) (k : Stack) (paid : Nat) :
    Nonempty (Travel (q:=.run b (extend x ρ)) p c a k paid) := by
  cases p with
  | run _ _ σ admissible fits =>
    cases admissible with
    | bind h1 h2 =>
      obtain ⟨v,f,rv,made,run⟩ := actualReturn left h1 σ fits
      obtain ⟨n,positive,span⟩ := bindFocus made run c a k
      exact ⟨⟨.run _ _ _ h2 (Aligned.push fits rv),
        resumeCache f _ σ v c.value a,resumeAccept f _ σ v c.value a,
        rfl,rfl,n,fun _ => positive,span⟩⟩

def Travel.compose {p q r : Job} {s : Port p} {c a : Atom} {k : Stack} {i j : Nat}
    (h : Travel (q:=q) s c a k i) (t : Travel (q:=r) h.target h.cache h.accept k j) :
    Travel (q:=r) s c a k (i+j) :=
  ⟨t.target,t.cache,t.accept,t.sameCache.trans h.sameCache,
    t.sameAccept.trans h.sameAccept,h.cost+t.cost,
    fun hp => by
      by_cases hpos : 0 < i
      · have hactual := h.productive hpos
        omega
      · have tactual := t.productive (by omega)
        omega,
    h.actual.append t.actual⟩


open Aperture.Tier.RigidLazyCompiler (FocusSpan)

theorem actualFocus {n p q} (h : FocusSpan n p q) (s : Port p)
    (c a : Atom) (k : Stack) : Nonempty (Travel (q:=q) s c a k n) := by
  induction h generalizing c a with
  | empty => exact ⟨⟨s,c,a,rfl,rfl,0,by omega,.nil⟩⟩
  | @call ρ i j t n step ih =>
    obtain ⟨entry⟩ := callFocus s c a k
    obtain ⟨rest⟩ := ih entry.target entry.cache entry.accept
    simpa only [Nat.add_comm 1 n] using (Nonempty.intro (entry.compose rest))
  | @beta ρ m arg t n step ih =>
    obtain ⟨entry⟩ := betaFocus s c a k
    obtain ⟨rest⟩ := ih entry.target entry.cache entry.accept
    simpa only [Nat.add_comm 1 n] using (Nonempty.intro (entry.compose rest))
  | @bind ρ m b x t n h known step ih =>
    obtain ⟨entry⟩ := finishedLeft (known (fun _ => 0)) s c a k (h+1)
    obtain ⟨rest⟩ := ih entry.target entry.cache entry.accept
    simpa only [Nat.add_comm (h+1) n, Nat.add_assoc] using
      (Nonempty.intro (entry.compose rest))
  | comp h t ih jh =>
    obtain ⟨x⟩ := ih s c a
    obtain ⟨y⟩ := jh x.target x.cache x.accept
    exact ⟨x.compose y⟩

#print axioms actualFocus


section SourceRoot
open Aperture.Tier.RigidLazyCompiler
open RichGentzen.Signed StockIndexedCutTree
open StockArithmeticTerminal (badRoof)

theorem seededFocus (F : Frame) (good : badRoof (bracket F) = true) (e : E) (ρ : Env) :
    FocusSpan (seedTicks F) (.run (closeSeed F e) ρ) (.run e (seedCap F ρ)) := by
  induction F generalizing e with
  | nil => exact .empty _
  | cons row F ih =>
    rcases row with ⟨r,s⟩
    cases s with
    | pos a =>
      exact False.elim (StockArithmeticTerminal.badPositive good a
        (by simp [StockIndexedCutTree.ITree.bracket_cons]))
    | neg a =>
      have inherited : StockArithmeticTerminal.bad a = true ∧
          badRoof (bracket F) = true := by
        simpa [StockIndexedCutTree.ITree.bracket_cons,badRoof,StockArithmeticTerminal.badRow]
          using good
      have tail := FocusSpan.bind (badTermActual a (seedCap F ρ))
        (.empty (.run e (extend (badSeat a (seedCap F ρ)) (seedCap F ρ))))
      simpa only [Nat.zero_add,seedTicks,closeSeed,seedCap] using (ih inherited.2 (.bind (badTerm a) e)).comp tail

theorem exactLaunch {F : Frame} (b : Body F) (quiet : QuietCode b.1) (ρ : Locals) :
    let p := Port.run (closeSeed F b.1) Data.free ρ (closeSeedQuiet F b.1 quiet)
    ∀ fit : Aligned Data.free ρ,
      Span (.eval (BadQuote.launch b) ρ .done) 2
        ((p fit).start (.literal (.lam (.var 0)) ρ) (.literal (.lam (.var 1)) ρ) .done) :=
  fun _ => .cons .app (.cons .app .nil)

theorem sourceArrives {F : Frame} (ok : badRoof (bracket F) = true)
    (b : Body F) (quiet : QuietCode b.1) :
    ∃ (p : Port (.run b.1 (seedCap F Data.free))) (c a : Atom) (h : Nat),
      Span (.eval (BadQuote.launch b) Value.free .done) h (p.start c a .done) := by
  let p := Port.run (closeSeed F b.1) Data.free Value.free (closeSeedQuiet F b.1 quiet)
    Rep.free
  obtain ⟨w⟩ := actualFocus (seededFocus F ok b.1 Data.free) p
    (.literal (.lam (.var 0)) Value.free) (.literal (.lam (.var 1)) Value.free) .done
  exact ⟨w.target,w.cache,w.accept,2+w.cost,(exactLaunch b quiet Value.free Rep.free).append w.actual⟩

theorem focusedPays {F : Frame} (ok : badRoof (bracket F) = true)
    (b : Body F) (quiet : QuietCode b.1) {n p q} (edge : FocusSpan n p q)
    (s : Port p) (c a : Atom) (k : Stack) {h : Nat}
    (arrived : Span (.eval (BadQuote.launch b) Value.free .done) h (s.start c a k)) :
    ∃ w : Travel (q:=q) s c a k n,
      Span (.eval (BadQuote.launch b) Value.free .done) (h+w.cost)
        (w.target.start w.cache w.accept k) ∧
      BadQuote.quote ok b quiet - (h+w.cost) + w.cost = BadQuote.quote ok b quiet - h ∧
      (0 < n → BadQuote.quote ok b quiet - (h+w.cost) < BadQuote.quote ok b quiet - h) := by
  obtain ⟨w⟩ := actualFocus edge s c a k
  have real := arrived.append w.actual
  have bounded := BadQuote.launchPrefix ok b quiet real
  refine ⟨w,real,by omega,?_⟩
  intro pos
  have strict := w.productive pos
  omega

#print axioms seededFocus
#print axioms sourceArrives
#print axioms focusedPays
end SourceRoot

end Aperture.Pure.Oracle.QuietReaderFocus
