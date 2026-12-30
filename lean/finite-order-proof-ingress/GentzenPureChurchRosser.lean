import GentzenPureRedexTransport

namespace Aperture.Gentzen.TypedRedexEnvelope.PureTransport
open Aperture.Pure.Oracle.EagerPairIngress (QuietValue)
open Aperture.Pure.Oracle.EagerPairIngress.CostWriter (writer encode)
open Aperture.Pure.Oracle.EagerPairIngress.CostQuotePR (sizeQuote)
open Aperture.Bridge (test)
open Aperture.Pure (T extend ren liftRen up shift sub plug subRen subId subPlug)

inductive Parallel : T → T → Prop where
  | var (i : Nat) : Parallel (.var i) (.var i)
  | stop : Parallel .z .z
  | lam {u v} : Parallel u v → Parallel (.lam u) (.lam v)
  | q {u v} : Parallel u v → Parallel (.q u) (.q v)
  | app {f g a b} : Parallel f g → Parallel a b → Parallel (.app f a) (.app g b)
  | beta {u v a b} :
      Parallel u v → Parallel a b → Parallel (.app (.lam u) a) (plug v b)

theorem Parallel.refl (t : T) : Parallel t t := by
  induction t with
  | var i => exact .var i
  | z => exact .stop
  | lam _ ih => exact .lam ih
  | q _ ih => exact .q ih
  | app _ _ ih jh => exact .app ih jh

theorem renAsSub (r : Nat → Nat) (t : T) :
    ren r t = sub (T.var ∘ r) t := by rw [← subRen,subId]

theorem renPlug (r : Nat → Nat) (b x : T) :
    ren r (plug b x) = plug (ren (liftRen r) b) (ren r x) := by
  have l : up (T.var ∘ r) = T.var ∘ liftRen r := by
    funext i
    cases i <;> rfl
  rw [renAsSub,subPlug,l,← renAsSub,← renAsSub]

theorem Parallel.rename {u v : T} (p : Parallel u v) (r : Nat → Nat) :
    Parallel (ren r u) (ren r v) := by
  induction p generalizing r with
  | var i => exact .var (r i)
  | stop => exact .stop
  | lam _ ih => exact .lam (ih _)
  | q _ ih => exact .q (ih _)
  | app _ _ ih jh => exact .app (ih _) (jh _)
  | beta _ _ ih jh =>
    rw [renPlug]
    exact .beta (ih _) (jh _)

theorem parallelUp {σ τ : Aperture.Pure.Env} (h : ∀ i, Parallel (σ i) (τ i)) :
    ∀ i, Parallel (up σ i) (up τ i)
  | 0 => .var 0
  | i+1 => (h i).rename Nat.succ

theorem Parallel.subst {u v : T} (p : Parallel u v) {σ τ : Aperture.Pure.Env}
    (h : ∀ i, Parallel (σ i) (τ i)) :
    Parallel (sub σ u) (sub τ v) := by
  induction p generalizing σ τ with
  | var i => exact h i
  | stop => exact .stop
  | lam _ ih => exact .lam (ih (parallelUp h))
  | q _ ih => exact .q (ih h)
  | app _ _ ih jh => exact .app (ih h) (jh h)
  | beta _ _ ih jh =>
    rw [subPlug]
    exact .beta (ih (parallelUp h)) (jh h)

def develop : T → T
  | .var i => .var i
  | .z => .z
  | .lam u => .lam (develop u)
  | .q u => .q (develop u)
  | .app (.lam u) a => plug (develop u) (develop a)
  | .app f a => .app (develop f) (develop a)

theorem Parallel.triangle {u v : T} (p : Parallel u v) : Parallel v (develop u) := by
  induction p with
  | var i => exact .var i
  | stop => exact .stop
  | lam _ ih => exact .lam ih
  | q _ ih => exact .q ih
  | @app f g a b pr pa ih jh =>
    cases f with
    | lam body =>
      cases pr with
      | lam prop =>
        cases ih with
        | lam bd => exact .beta bd jh
    | var i => exact .app ih jh
    | z => exact .app ih jh
    | app f x => exact .app ih jh
    | q u => exact .app ih jh
  | @beta u v a b _ _ ih jh =>
    exact ih.subst (fun i => by
      cases i with
      | zero => exact jh
      | succ j => exact .var j)

theorem Parallel.diamond {u v w : T} (p : Parallel u v) (q : Parallel u w) :
    ∃ l, Parallel v l ∧ Parallel w l :=
  ⟨develop u,p.triangle,q.triangle⟩

theorem BetaT.parallel {u v : T} (p : BetaT u v) : Parallel u v := by
  induction p with
  | root => exact .beta (.refl _) (.refl _)
  | left _ ih => exact .app ih (.refl _)
  | right _ ih => exact .app (.refl _) ih
  | lam _ ih => exact .lam ih
  | q _ ih => exact .q ih

theorem Many.trans {a b c : T} (p : Many a b) (q : Many b c) : Many a c := by
  induction p with
  | nil => exact q
  | cons r _ ih => exact .cons r (ih q)

theorem Many.left {f g : T} (p : Many f g) (x : T) : Many (.app f x) (.app g x) := by
  induction p with
  | nil => exact .nil
  | cons r _ ih => exact .cons (.left r) ih

theorem Many.right {u v : T} (p : Many u v) (f : T) : Many (.app f u) (.app f v) := by
  induction p with
  | nil => exact .nil
  | cons r _ ih => exact .cons (.right r) ih

theorem Many.lam {u v : T} (p : Many u v) : Many (.lam u) (.lam v) := by
  induction p with
  | nil => exact .nil
  | cons r _ ih => exact .cons (.lam r) ih

theorem Many.q {u v : T} (p : Many u v) : Many (.q u) (.q v) := by
  induction p with
  | nil => exact .nil
  | cons r _ ih => exact .cons (.q r) ih

theorem Parallel.linear {u v : T} (p : Parallel u v) : Many u v := by
  induction p with
  | var _ | stop => exact .nil
  | lam _ ih => exact ih.lam
  | q _ ih => exact ih.q
  | app _ _ ih jh => exact (ih.left _).trans (jh.right _)
  | beta _ _ ih jh => exact (ih.lam.left _).trans ((jh.right _).trans (.cons .root .nil))

inductive PMany : T → T → Prop where
  | nil {x : T} : PMany x x
  | cons {x y w : T} : Parallel x y → PMany y w → PMany x w

theorem PMany.linear {u v : T} (p : PMany u v) : Many u v := by
  induction p with
  | nil => exact .nil
  | cons r _ ih => exact r.linear.trans ih

theorem Many.parallel {u v : T} (p : Many u v) : PMany u v := by
  induction p with
  | nil => exact .nil
  | cons r _ ih => exact .cons r.parallel ih

theorem Parallel.strip {a b c : T} (p : Parallel a b) (q : PMany a c) :
    ∃ t, PMany b t ∧ Parallel c t := by
  induction q generalizing b with
  | nil => exact ⟨b,.nil,p⟩
  | cons s _ ih =>
    obtain ⟨l,e,f⟩ := p.diamond s
    obtain ⟨t,g,h⟩ := ih f
    exact ⟨t,.cons e g,h⟩

theorem PMany.confluent {a b c : T} (p : PMany a b) (q : PMany a c) :
    ∃ t, PMany b t ∧ PMany c t := by
  induction p generalizing c with
  | nil => exact ⟨c,q,.nil⟩
  | cons s _ ih =>
    obtain ⟨l,e,f⟩ := s.strip q
    obtain ⟨t,g,h⟩ := ih e
    exact ⟨t,g,.cons f h⟩

theorem churchRosser : ChurchRosser := by
  intro a b c l r
  obtain ⟨t,p,q⟩ := l.parallel.confluent r.parallel
  exact ⟨t,p.linear,q.linear⟩

#print axioms Parallel.triangle
#print axioms churchRosser

theorem kernelPRBound {Γ : List Ty} {a : Ty}
    {m ρ v n} (run : QuietValue m ρ v n) (p c μ L : Nat) (t : Expr Γ a)
    (writerExact : erase t = writer m (encode (.var p) ∘ ρ) (.var p) (.lam (.lam (.var 0))) (.var c))
    (depth : t.maxType ≤ 4*μ+8) (size : t.size ≤ 4*32^L) :
    n ≤ test sizeQuote μ L :=
  conditionalPRBound churchRosser run p c μ L t writerExact depth size

#print axioms kernelPRBound

end Aperture.Gentzen.TypedRedexEnvelope.PureTransport
