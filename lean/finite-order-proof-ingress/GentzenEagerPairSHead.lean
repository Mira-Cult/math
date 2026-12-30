import SourceProofTransport.Calculus.GentzenEagerPairSIngress

namespace Aperture.Pure.Oracle.EagerPairIngress
open Aperture.Pure

inductive HeadSpan : T → Nat → T → Prop where
  | nil {s} : HeadSpan s 0 s
  | cons {a b c n} : Head a b → HeadSpan b n c → HeadSpan a (n+1) c

theorem HeadSpan.append {a b c : T} {m n : Nat} (x : HeadSpan a m b)
    (y : HeadSpan b n c) : HeadSpan a (m+n) c := by
  induction x with
  | nil => simpa using y
  | @cons a d b m s _ ih => simpa only [Nat.succ_add] using HeadSpan.cons s (ih y)

theorem HeadSpan.preservesSees {a b : T} {n : Nat} (x : HeadSpan a n b) (t : Tree Nat) :
    Sees a t ↔ Sees b t := by
  induction x with
  | nil => rfl
  | cons s _ ih => exact (Tier.Factor.headIff s).trans ih

theorem actualTwoHeads (m : S) (ρ : Locals) (v : Value) (c : T) :
    HeadSpan (.app (.app (image (.clos m ρ)) (image v)) c) 2
      (Pure.compile m (env (extend v ρ)) (callK c)) := by
  rw [image, closure]
  refine .cons (.left .beta) ?_
  rw [plug,sub]
  refine .cons .beta ?_
  rw [plug,subComp]
  have e : sub (extend c T.var) ∘ up (extend (image v) T.var) = double (image v) c := by
    funext i
    cases i with
    | zero => rfl
    | succ i => exact dropShift c (extend (image v) T.var i)
  rw [e, subCompile, subCall, subBodyArgs, envExtend]
  exact .nil

/-- A retained CPS image, not the canonical context of the printed
machine stack.  In particular actual return wrappers are retained. -/
inductive View : Config → T → Prop where
  | eval {m ρ k b} : Context k b → View (.eval m ρ k) (Pure.compile m (env ρ) b)
  | ret {v k b} : Context k b → View (.ret v k) (plug b (image v))
  | call {f a k c} :
      Context k (callK c) → View (.call f a k) (.app (.app (image f) (image a)) c)

def entryWeight : Config → Nat
  | .call (.clos ..) _ _ => 2
  | _ => 0

theorem actualEntryFromView {m ρ v k a} (r : View (.call (.clos m ρ) v k) a) :
    ∃ b, HeadSpan a 2 b ∧ View (.eval m (extend v ρ) k) b := by
  cases r with
  | call ctx => exact ⟨_, actualTwoHeads m ρ v _, .eval ctx⟩

private theorem returnStep {v k b q} (ctx : Context k b)
    (e : QuietStep (.ret v k) q) :
    ∃ n t, HeadSpan (plug b (image v)) n t ∧ View q t := by
  induction ctx generalizing q with
  | done => cases e
  | arg ctx ih =>
    cases e
    rw [plugArg]
    exact ⟨0, _, .nil, .eval (.fn ctx)⟩
  | fn ctx ih =>
    cases e
    rw [plugApply]
    exact ⟨0, _, .nil, .call (.resume ctx)⟩
  | more _ _ => cases e
  | resume ctx ih =>
    obtain ⟨n,t,p,h⟩ := ih e
    rw [plugCall]
    exact ⟨n+1, t, .cons .beta p, h⟩

theorem upward {s t : Config} {a : T} (e : QuietStep s t) (r : View s a) :
    ∃ n b, HeadSpan a n b ∧ View t b ∧ entryWeight s ≤ n := by
  cases e with
  | app =>
    cases r with
    | eval ctx => exact ⟨0, _, .nil, .eval (.arg ctx), Nat.le_refl _⟩
  | var =>
    cases r with
    | eval ctx => exact ⟨0, _, .nil, .ret ctx, Nat.le_refl _⟩
  | lam =>
    cases r with
    | eval ctx => exact ⟨0, _, .nil, .ret ctx, Nat.le_refl _⟩
  | arg =>
    cases r with
    | ret ctx =>
      obtain ⟨n,b,p,h⟩ := returnStep ctx .arg
      exact ⟨n,b,p,h,Nat.zero_le _⟩
  | fn =>
    cases r with
    | ret ctx =>
      obtain ⟨n,b,p,h⟩ := returnStep ctx .fn
      exact ⟨n,b,p,h,Nat.zero_le _⟩
  | beta =>
    obtain ⟨b,p,h⟩ := actualEntryFromView r
    exact ⟨2,b,p,h,Nat.le_refl _⟩

theorem mapQuiet {a b : Config} {n : Nat} (s : Span a n b)
    {t : T} (h : View a t) : ∃ k u, HeadSpan t k u ∧ View b u := by
  induction s generalizing t with
  | nil => exact ⟨0,t,.nil,h⟩
  | cons step _ ih =>
    obtain ⟨j,m,p,v,_⟩ := upward step h
    obtain ⟨k,u,q,w⟩ := ih v
    exact ⟨j+k,u,p.append q,w⟩

theorem sourcePairStrict (x : Inlet) {t : T} (h : View x.actualCall t) :
    ∃ k u, HeadSpan t (2+k) u ∧ View x.enteredM u := by
  obtain ⟨m,a,v⟩ := actualEntryFromView h
  obtain ⟨k,u,tail,endView⟩ := mapQuiet x.full v
  exact ⟨k,u,a.append tail,endView⟩

theorem markedSecondEntry (x : Inlet) {t : T} (h : View x.pendingSecond t) :
    ∃ u, HeadSpan t 2 u ∧ View x.enteredM u :=
  actualEntryFromView h

#print axioms actualTwoHeads
#print axioms upward
#print axioms sourcePairStrict
#print axioms markedSecondEntry

/-- The local booking is a syntactic finite corridor, not a
normalization length for the body at its far endpoint. -/
inductive Booked : Config → Nat → Config → Prop where
  | finish {c} : Booked c 0 c
  | paid {a b c n} : QuietStep a b → Booked b n c → Booked a (n+1) c

theorem Span.book {a b : Config} {n : Nat} (p : Span a n b) : Booked a n b := by
  induction p with
  | nil => exact .finish
  | cons q _ ih => exact .paid q ih

theorem Booked.first {a b : Config} {n : Nat} (p : Booked a (n+1) b) :
    ∃ s, QuietStep a s ∧ Booked s n b := by
  cases p with
  | paid q rest => exact ⟨_,q,rest⟩

theorem sourcePairBooked (x : Inlet) : Booked x.actualCall 73 x.enteredM :=
  x.fromActualCall.book

/-- One fixed real S numerical draw uses that same reply in T;
    its own post-reply adapter is exactly one head beta. -/
theorem actualDrawBranch {ρ k a} (v : View (.eval .draw ρ k) a) (n : Nat) :
    ∃ f t, a = .q f ∧ HeadSpan (.app f (church n)) 1 t ∧ View (.ret (.num n) k) t := by
  cases v with
  | eval ctx =>
    refine ⟨_,_,rfl,.cons .beta ?_,.ret ctx⟩
    rw [plugDraw]
    exact .nil

#print axioms sourcePairBooked
#print axioms actualDrawBranch

end Aperture.Pure.Oracle.EagerPairIngress
