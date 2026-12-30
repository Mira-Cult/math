import SourceProofTransport.Calculus.GentzenEffectiveHigherE

namespace Aperture.Tier.GentzenTypedECompositional.OnlineQuote.Higher
open Aperture.Pure.Oracle (E Data)
open Aperture.Pure (extend)
open Aperture.Descent (Stream)

inductive Aligned {A B : Type} (r : A → B → Prop) : Plan A → Plan B → Prop where
  | done {a b} : r a b → Aligned r (.done a) (.done b)
  | tick {a b} : Aligned r a b → Aligned r (.tick a) (.tick b)
  | ask {i f g} : (∀ n, Aligned r (f n) (g n)) → Aligned r (.ask i f) (.ask i g)

theorem Aligned.bind {A B C D : Type} {r : A → B → Prop} {s : C → D → Prop}
    {a : Plan A} {b : Plan B} {f : A → Plan C} {g : B → Plan D}
    (h : Aligned r a b) (ret : ∀ x y, r x y → Aligned s (f x) (g y)) :
    Aligned s (a.bind f) (b.bind g) := by
  induction h with
  | done h => exact ret _ _ h
  | tick _ ih => exact .tick ih
  | ask _ ih => exact .ask ih

theorem Aligned.observe {A B : Type} {r : A → B → Prop} {a : Plan A} {b : Plan B}
    (h : Aligned r a b) (g : Stream) :
    a.trace g = b.trace g ∧ r (a.result g) (b.result g) := by
  induction h with
  | done h => exact ⟨rfl,h⟩
  | tick _ ih => exact ⟨congrArg _ ih.1,ih.2⟩
  | @ask i f h _ ih => exact ⟨congrArg _ (ih (g i)).1,(ih (g i)).2⟩

theorem Aligned.rank {A B : Type} {r : A → B → Prop} {a : Plan A} {b : Plan B}
    (h : Aligned r a b) : a.rankExpr = b.rankExpr := by
  induction h with
  | done => rfl
  | tick _ ih => exact congrArg RankExpr.successor ih
  | ask _ ih => exact congrArg RankExpr.limitStep (funext ih)

def Related : (a : Ty) → {x y : Data} → Value a x → Value a y → Prop
  | .ground, _, _, v,w => v.1 = w.1
  | .arr a b, _, _, f,g =>
      ∀ x y (vx : Value a x) (vy : Value a y), Related a vx vy →
        Aligned (fun d e => Related b d.2 e.2) (f x vx).plan (g y vy).plan
  | .all _ _ , _, _, _,_ | .var _, _, _, _,_ | .app _ _ _, _, _, _,_ => False

abbrev Returned (a : Ty) (x y : (d : Data) × Value a d) := Related a x.2 y.2

structure Route (G H : List Ty) where
  slot : Nat → Nat
  valid : ∀ {i a}, G[i]? = some a → H[slot i]? = some a

def extendRoute (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i+1 => f i + 1

def Route.push {G H : List Ty} (r : Route G H) (a : Ty) : Route (a::G) (a::H) :=
  ⟨extendRoute r.slot,fun {i _} h => by
    cases i with
    | zero => exact h
    | succ => exact r.valid h⟩

def EnvRelated {G H : List Ty} (r : Route G H) {u v : Env}
    (U : EnvMatches G u) (V : EnvMatches H v) : Prop :=
  ∀ {i a} (h : G[i]? = some a), Related a (U h) (V (r.valid h))

theorem EnvRelated.push {G H : List Ty} {r : Route G H} {u v : Env}
    {U : EnvMatches G u} {V : EnvMatches H v} (h : EnvRelated r U V)
    {a x y} {p : Value a x} {q : Value a y} (rel : Related a p q) :
    EnvRelated (r.push a) (U.push p) (V.push q) := by
  intro i b lookup
  cases i with
  | zero =>
    have this : a = b := Option.some.inj lookup
    subst b
    exact rel
  | succ i => exact h (i:=i) (a:=b) lookup

/-- Exact, syntax-directed capture map: no uniform completion bound and
no rebuilding a closure from its result. The indices alone change. -/
def Code.transport {G H : List Ty} {e : E} {a : Ty} (p : Code G e a)
    (r : Route G H) : (d : E) × Code H d a :=
  match p with
  | .ret h => ⟨_,.ret (r.valid h)⟩
  | .lam p => ⟨_,.lam (p.transport (r.push _)).2⟩
  | .zero => ⟨_,.zero⟩
  | .succ h => ⟨_,.succ (r.valid h)⟩
  | .call f x => ⟨_,.call (r.valid f) (r.valid x)⟩
  | .bind p q => ⟨_,.bind (p.transport r).2 (q.transport (r.push _)).2⟩
  | .recN z h n => ⟨_,.recN (r.valid z) (r.valid h) (r.valid n)⟩

theorem iterate_aligned {a : Ty} {z v f g : Data} {pz : Value a z} {qz : Value a v}
    {pf : Value (.arr .ground (.arr a a)) f} {qf : Value (.arr .ground (.arr a a)) g}
    (hz : Related a pz qz) (hf : Related (.arr .ground (.arr a a)) pf qf) (n : Nat) :
    Aligned (Returned a)
      (Online.iterate pz (fun i => pf (.num i) ⟨i,rfl⟩) n).plan
      (Online.iterate qz (fun i => qf (.num i) ⟨i,rfl⟩) n).plan := by
  induction n with
  | zero => exact .tick (.done hz)
  | succ n ih =>
    change Aligned (Returned a) (.tick _) (.tick _)
    apply Aligned.tick
    apply ih.bind
    intro x y hxy
    change Aligned (Returned a) (.tick _) (.tick _)
    apply Aligned.tick
    apply (hf (.num n) (.num n) ⟨n,rfl⟩ ⟨n,rfl⟩ rfl).bind
    intro b c hb
    exact hb x.1 y.1 x.2 y.2 hxy

/-- This is an all-answer, typed commuting law, stronger than equality
under one oracle or similarity of returned closure shapes. -/
theorem Code.transport_aligned {G : List Ty} {e : E} {a : Ty} (p : Code G e a)
    {H : List Ty} (r : Route G H) {u v : Env}
    (U : EnvMatches G u) (V : EnvMatches H v) (rel : EnvRelated r U V) :
    Aligned (Returned a)
      (p.normalize u U).plan ((p.transport r).2.normalize v V).plan := by
  induction p generalizing H u v with
  | ret h => exact .tick (.done (rel h))
  | lam p ih =>
    apply Aligned.tick
    apply Aligned.done
    intro x y px py h
    exact .tick (ih (r.push _) (U.push px) (V.push py) (rel.push h))
  | zero => exact .tick (.done rfl)
  | succ h => exact .tick (.done (congrArg (·+1) (rel h)))
  | call f x => exact .tick ((rel f) _ _ (U x) (V (r.valid x)) (rel x))
  | bind p q ih jh =>
    change Aligned _ (.tick _) (.tick _)
    exact .tick ((ih r U V rel).bind fun x y h =>
      jh (r.push _) (U.push x.2) (V.push y.2) (rel.push h))
  | recN z f n =>
    have eq : (U n).1 = (V (r.valid n)).1 := rel n
    change Aligned _ (.tick _) (.tick _)
    apply Aligned.tick
    conv => rhs; rw [← eq]
    exact iterate_aligned (rel z) (rel f) _

/-- The application chooses the *actual* handed value and its actual
operand; the first call node is never allocated by closure return. -/
theorem Code.actual_handed_head {G : List Ty} {a b : Ty} {i j : Nat}
    (f : G[i]? = some (.arr a b)) (x : G[j]? = some a)
    (u : Env) (U : EnvMatches G u) :
    ((Code.call f x).normalize u U).plan =
      .tick (((U f) (u j) (U x)).plan) := rfl

/-- Under actual captured lambda introduction, its later application
prepends exactly the actual argument to its original capture. -/
theorem Code.selected_capture_beta {G : List Ty} {e : E} {a b : Ty}
    (p : Code (a::G) e b) (u : Env) (U : EnvMatches G u) {x : Data}
    (X : Value a x) :
    (((Code.lam p).normalize u U).plan.bind
      (fun f => (f.2 x X).plan)) =
        .tick (.tick (p.normalize (extend x u) (U.push X)).plan) := rfl

#print axioms Code.transport_aligned
#print axioms Aligned.rank
#print axioms Code.actual_handed_head
#print axioms Code.selected_capture_beta
end Aperture.Tier.GentzenTypedECompositional.OnlineQuote.Higher

