import GradedClocks.Internal.ApertureTierLK
import GradedClocks.Internal.ApertureTierNumber
import GradedClocks.Internal.ApertureTierNumeric
import GradedClocks.Internal.ApertureTierStabilize

/-! Numeric stabilizers and witness specialization. In an existential
introduction evaluate the expression at the caller's actual environment,
under the supplied consumer and proof; neither may be dropped. -/
namespace Aperture.Tier.Source
open Z3Source Pure.Oracle Descent
open Aperture.Pure (extend)
open Tame (Check)
local infixr:67 " +: " => Frame.push

variable {c : Ctx} {L K : List Fm} {a : Fm}

def numeric : Numeric where
  mem c t i ht hi := {
    term Δ := .bind (number t Δ) (.call (Δ.st .nat i + 1) 0)
    typed Δ := .bind (numberTyped t Δ ht)
      (.call (a := N) (b := sty (.var i)) (Δ.fields .nat i hi).1 rfl)
    sound := by
      intro Δ g R v ρ ok
      obtain ⟨z,hz,p⟩ := (ok.2 .nat i hi).1 (num v.nums t)
      exact ⟨z,.bind (numberRun t Δ ht ok) (.call hz),p⟩ }
  all c h a d := {
    term Δ := Stabilize.step (d.term ((jt (fn N (ty a)) +: Δ).pushNum h))
    typed := by
      intro Δ
      have e := d.typed ((jt (fn N (ty a)) +: Δ).pushNum h)
      rw [gradePush] at e
      exact Stabilize.stepTyped (a := N) (b := ty a) e
    sound := by
      intro Δ g R v ρ ok
      apply Stabilize.allSound (A := fun i => sem g R a (v.num i))
      intro z i _
      exact d.sound _ _ _ _ _ (pushNumReady h (pushReady ok _ z) i) }

namespace Num
def specialize {x : NumTm} (good : x.wf c = true)
    (d : Proof c (a.subst .nat 0 (.num x) :: L) K) :
    Proof c (.all .nat a :: L) K where
  term := fun Δ l k => .bind (number x Δ) (.bind (.call (l.top+1) 0)
    (d.term (ty (a.subst .nat 0 (.num x)) +: N +: Δ)
      (.add 0 rfl ((l.tail.up _).up _)) ((k.up _).up _)))
  typed := by
    intro Δ l k
    exact .bind (numberTyped x Δ good) (.bind
      (.call (a := N) (b := ty (a.subst .nat 0 (.num x)))
        (by rw [tySub]; exact l.typed) rfl)
      (d.typed (ty (a.subst .nat 0 (.num x)) +: N +: Δ)
        (.add 0 rfl ((l.tail.up _).up _)) ((k.up _).up _)))
  sound := by
    intro Δ l k g R v ρ ok hl hk
    obtain ⟨z,hz,valid⟩ := Ports.good hl (num v.nums x)
    have body : pos g R v (a.subst .nat 0 (.num x)) z := by
      rw [pos,semAt]; exact valid
    obtain ⟨y,hy,done⟩ := d.sound (ty (a.subst .nat 0 (.num x)) +: N +: Δ)
      (.add 0 rfl ((l.tail.up _).up _)) ((k.up _).up _) g R v
      (extend z (extend (.num (num v.nums x)) ρ)) (pushReady (pushReady ok _ _) _ _)
      ⟨body,Ports.later (Ports.later (Ports.rest hl) _ _) _ _⟩ (Ports.later (Ports.later hk _ _) _ _)
    exact ⟨y,.bind (numberRun x Δ good ok) (.bind (.call hz) hy),done⟩

def package (a : Fm) (x : NumTm) (Δ : Frame c) :=
  E.bind (number x (fn N (dual a) +: ty a +: Δ)) (.bind (.call 1 0) (.call 0 3))

def exhibit {x : NumTm} (good : x.wf c = true)
    (d : Proof c L (a.subst .nat 0 (.num x) :: K)) :
    Proof c L (.ex .nat a :: K) where
  term := fun Δ l k => .bind (.lam (.bind (.lam (package a x Δ)) (.call (k.top+2) 0)))
    (d.term (dual (a.subst .nat 0 (.num x)) +: Δ) (l.up _) (.add 0 rfl (k.tail.up _)))
  typed := by
    intro Δ l k
    apply Check.bind _ (d.typed (dual (a.subst .nat 0 (.num x)) +: Δ)
      (l.up _) (.add 0 rfl (k.tail.up _)))
    unfold dual
    rw [tySub]
    exact .lam (.bind (a := existentialT .nat (ty a)) (.lam
      (.bind (numberTyped x (fn N (dual a) +: ty a +: Δ) good)
        (.bind (a := fn (ty a) N) (.call (a := N) rfl rfl)
          (.call (a := ty a) rfl rfl)))) (.call (a := existentialT .nat (ty a)) k.typed rfl))
  sound := by
    intro Δ l k g R v ρ ok hl hk
    let go := E.bind (.lam (package a x Δ)) (.call (k.top+2) 0)
    have next : neg g R v (a.subst .nat 0 (.num x)) (.clos go ρ) := by
      intro u hu
      rw [semAt] at hu
      have pack : pos g R v (.ex .nat a) (.clos (package a x Δ) (extend u ρ)) := by
        intro h hh
        have ev := numberRun x (fn N (dual a) +: ty a +: Δ)
          good (pushReady (pushReady ok _ u) _ h)
        obtain ⟨t,ht,ts⟩ := hh (num v.nums x)
        obtain ⟨z,hz,ok⟩ := ts u hu
        exact ⟨z,.beta (.bind ev (.bind (.call ht) (.call hz))),ok⟩
      obtain ⟨z,hz,valid⟩ := Ports.good hk _ pack
      exact ⟨z,.beta (.bind .lam (.call hz)),valid⟩
    obtain ⟨z,hz,valid⟩ := d.sound (dual (a.subst .nat 0 (.num x)) +: Δ)
      (l.up _) (.add 0 rfl (k.tail.up _)) g R v (extend (.clos go ρ) ρ)
      (pushReady ok _ _) (Ports.later hl _ _) ⟨next,Ports.later (Ports.rest hk) _ _⟩
    exact ⟨z,.bind .lam hz,valid⟩

end Num

def numAllL (c : Ctx) (a : Fm) (t : Tm) : UniversalL c .nat a t := by
  intro h L K _ p
  obtain ⟨x,rfl,ok⟩ := numericCell c t ((Bool.and_eq_true _ _).mp h).2
  exact Num.specialize (a := a) ok p

def numExR (c : Ctx) (a : Fm) (t : Tm) : ExistsR c .nat a t := by
  intro h L K _ p
  obtain ⟨x,rfl,ok⟩ := numericCell c t ((Bool.and_eq_true _ _).mp h).2
  exact Num.exhibit (a := a) ok p

variable {v : Assignment} {g : Stream} {R : PRel} {ρ : Pure.Oracle.Env} {Δ : Frame c}

namespace Ports
variable {Γ : List Ty} {u t : Fm → Ty} {P Q : Fm → PRel}

def map (f : Fm → Fm) (h : ∀ a, t a = u (f a)) :
    {L : List Fm} → Ports Γ t L → Ports Γ u (L.map f)
  | _, .nil => .nil
  | _, .add (a := a) i e r => .add i (e.trans (congrArg some (h a))) (map f h r)

theorem mapped (f : Fm → Fm) (h : ∀ a, t a = u (f a)) (eq : ∀ a, P a = Q (f a))
    {x : Ports Γ t L} (ok : valid P ρ x) : valid Q ρ (x.map f h) := by
  induction x with
  | nil => trivial
  | @add a as i e r ih => exact ⟨eq a ▸ ok.1,ih ok.2⟩
end Ports

namespace Num

theorem atFresh (v : Assignment) (g R) (i : Nat) (a : Fm) :
    pos g R v a = pos g R (v.num i) (a.lift .nat 0) := by
  simp only [pos,semLift,skipZero]

variable (e : c.allows .nat = true)

def above (l : Ls Δ L) : Ls (Δ.pushNum e) (L.map (Fm.lift .nat 0)) :=
  (l.map _ (fun a => (tyLift 0 a).symm)).up N

def below (k : Rs Δ K) : Rs (Δ.pushNum e) (K.map (Fm.lift .nat 0)) :=
  (k.map _ (fun a => congrArg (fun t => fn t N) (tyLift 0 a).symm)).up N

theorem earlier {l : Ls Δ L} (h : Ports.valid (pos g R v) ρ l) (i : Nat) :
    Ports.valid (pos g R (v.num i)) (extend (.num i) ρ) (above e l) :=
  Ports.later (Ports.mapped _ _ (atFresh v g R i) h) _ _

theorem later {k : Rs Δ K} (h : Ports.valid (neg g R v) ρ k) (i : Nat) :
    Ports.valid (neg g R (v.num i)) (extend (.num i) ρ) (below e k) :=
  Ports.later (Ports.mapped _ _
    (fun a => congrArg (fun x => Arr g x R) (atFresh v g R i a)) h) _ _

def universality (e : c.allows .nat = true) (s : Stable (c.push .nat) a)
    (d : Proof (c.push .nat) (L.map (Fm.lift .nat 0)) (a :: K.map (Fm.lift .nat 0))) :
    Proof c L (.all .nat a::K) where
  term := fun Δ l k => .bind
    (.lam (realize s d (Δ.pushNum e) (above e l) (below e k.tail))) (.call (k.top+1) 0)
  typed := by
    intro Δ l k
    have d' := realizeTyped s d (Δ.pushNum e) (above e l) (below e k.tail)
    rw [gradePush] at d'
    exact .bind (.lam d') (.call (a := fn N (ty a)) k.typed rfl)
  sound := by
    intro Δ l k g R w ρ ok hl hk
    let body := realize s d (Δ.pushNum e) (above e l) (below e k.tail)
    have hf : pos g R w (.all .nat a) (.clos body ρ) := by
      intro i
      obtain ⟨v,hv,good⟩ := realizeSound s d (Δ.pushNum e) (above e l) (below e k.tail)
        g R (w.num i) _ (pushNumReady e ok i) (earlier e hl i) (later e (Ports.rest hk) i)
      exact ⟨v,.beta hv,good⟩
    obtain ⟨z,hz,valid⟩ := Ports.good hk _ hf
    exact ⟨z,.bind .lam (.call hz),valid⟩

def unpack (e : c.allows .nat = true)
    (d : Proof (c.push .nat) (a :: L.map (Fm.lift .nat 0)) (K.map (Fm.lift .nat 0))) :
    Proof c (.ex .nat a::L) K where
  term := fun Δ l k => .bind
    (.lam (.lam (d.term (ty a +: Δ.pushNum e) (.add 0 rfl ((above e l.tail).up _))
      ((below e k).up _)))) (.call (l.top+1) 0)
  typed := by
    intro Δ l k
    have d' := d.typed (ty a +: Δ.pushNum e) (.add 0 rfl ((above e l.tail).up _))
      ((below e k).up _)
    rw [gradePush] at d'
    exact .bind (.lam (.lam d')) (.call (a := fn N (dual a)) l.typed rfl)
  sound := by
    intro Δ l k g R w ρ ok hl hk
    let body := d.term (ty a +: Δ.pushNum e) (.add 0 rfl ((above e l.tail).up _))
      ((below e k).up _)
    have hf : All g (fun i => neg g R (w.num i) a) (.clos (.lam body) ρ) := by
      intro i
      refine ⟨_,.beta .lam,?_⟩
      intro x hx
      obtain ⟨z,hz,valid⟩ := d.sound (ty a +: Δ.pushNum e)
        (.add 0 rfl ((above e l.tail).up _)) ((below e k).up _) g R (w.num i)
        (extend x (extend (.num i) ρ)) (pushReady (pushNumReady e ok i) _ _)
        ⟨hx,Ports.later (earlier e (Ports.rest hl) i) _ _⟩ (Ports.later (later e hk i) _ _)
      exact ⟨z,.beta hz,valid⟩
    have call := Ports.good hl
    obtain ⟨z,hz,valid⟩ := call _ hf
    exact ⟨z,.bind .lam (.call hz),valid⟩

end Num

def numAllR (c : Ctx) (a : Fm) (side : Seq) : UniversalR c .nat a side :=
  fun h d =>
    let ok := (Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp h).1
    Num.universality (L := side.ant) (K := side.suc) ok.1 (stable numeric _ a ok.2) d

def numExL (c : Ctx) (a : Fm) (side : Seq) : ExistsL c .nat a side :=
  fun h d =>
    let ok := (Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp h).1
    Num.unpack (a := a) (L := side.ant) (K := side.suc) ok.1 d

end Aperture.Tier.Source
