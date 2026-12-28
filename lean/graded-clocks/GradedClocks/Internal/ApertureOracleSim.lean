import GradedClocks.Internal.ApertureOracleIter

namespace Aperture.Pure.Oracle
open Online

def Sim (st : Online.State) (op : Handler) : Job → Dialogue → Prop
  | .run m ρ, t => ∀ σ : Locals, (∀ i, Rel st op (ρ i) (σ i)) →
      Yields (compile m) σ (Impl st op t)
  | .invoke f a, t => ∀ g v, Rel st op f g → Rel st op a v → Calls g v (Impl st op t)
  | .iter z h n, t => Walk st op z h n t
  | .advance h n a, t => Advance st op h n a t

variable {st : Online.State} {op : Handler}

theorem extended {ρ : Env} {σ : Locals} {x v}
    (d : ∀ i, Rel st op (ρ i) (σ i)) (e : Rel st op x v) :
    ∀ i, Rel st op (extend x ρ i) (extend v σ i)
  | 0 => e
  | i+1 => d i

theorem getNum {n x v} (e : x = Data.num n) (h : Rel st op x v) : Num n v := by
  subst x
  cases h with | num d => exact d

theorem simulate (st : Online.State) (op : Handler) {j t} (h : Eval j t) : Sim st op j t := by
  induction h with
  | @ret i ρ =>
    intro σ d
    exact returning (var (d i))
  | lam =>
    intro σ d
    exact returning (lam (.clos d))
  | zero =>
    intro σ d
    apply returning
    intro k u post
    exact zeroOK σ k u (fun v hv => post v (.num hv))
  | @succ i n ρ e =>
    intro σ d
    apply returning
    intro k u post
    apply Runs.app
    apply succOK
    intro f hf
    apply Runs.arg
    apply Runs.var
    exact .fn (hf n _ (getNum e (d i)) k u (fun v hv => post v (.num hv)))
  | @call i j _ _ _ ih =>
    intro σ d k u post
    exact .app (.var (.arg (.var (.fn (ih _ _ (d i) (d j) k u post)))))
  | @bind m b ρ t k _ _ ih jh =>
    intro σ d
    apply seqOK (ih σ d) (k := k)
    apply lam
    intro x hx v hv l u cont
    exact .beta (jh x hx _ (extended d hv) l u cont)
  | @recN i j l _ _ _ e _ ih =>
    intro σ d
    exact recOK (d i) (d j) (getNum e (d l)) ih
  | beta _ ih =>
    intro g v hg hv k u post
    cases hg with
    | clos d => exact .beta (ih _ (extended d hv) k u post)
  | @read i =>
    intro g v hg hv k u post
    cases hg with
    | oracle r =>
      apply r i v (getNum rfl hv)
      intro f hf
      apply post
      intro p σ hp l s cont
      apply hf p σ hp
      intro a ha
      apply cont
      intro b obs hb
      exact ha b (fun j => obs (.num j)) (fun j w hw =>
        hb (.num j) (.next (j := j) .here) w (.num hw))
  | base => exact Walk.base
  | step _ _ ih jh => exact Walk.step ih jh
  | @advance h n a t k _ _ ih jh =>
    intro σ hh hn v hv l s cont
    apply Runs.beta
    have d : Yields (.app (.var 6) (.var 2)) (extend v σ) (Impl st op t) := by
      intro j u post
      exact .app (.var (.arg (.var (.fn (ih _ _ hh (.num hn) j u post)))))
    apply seqOK d (k := k) _ l s cont
    apply lam
    intro f hf g hg i o fin
    exact .beta (.app (.var (.arg (.var (.fn (jh f hf _ _ hg hv i o fin))))))

def liftPost (u : Nat → List Nat → Obs) : Post
  | .num i => u i
  | _ => fun _ => .leaf

theorem foldResult (op : Handler) (q : Addressed.Query) (p u) :
    fold op (result q) p (liftPost u) = interpret op q p u := by
  induction q generalizing p with
  | answer => rfl
  | read i f ih => simp only [fold,result,interpret,ih]

theorem leafNum {x q} (h : Has x (result q)) : ∃ i, x = .num i := by
  induction q with
  | answer i => cases h; exact ⟨i,rfl⟩
  | read i f ih => cases h with | next d => exact ih _ d

theorem realizes {r m q} (d : Eval (.run m initial) (result q)) (hr : Service st op r) :
    Yields (compile m) (extend r Value.free) (Computes st (interpret op q)) := by
  intro k t post
  apply simulate st op d _ (extended (fun _ => .free) (.oracle hr))
  intro f hf
  apply post
  intro p σ hp l s cont
  apply hf p σ hp
  intro g hg
  apply cont
  intro a u ha
  rw [← foldResult]
  apply hg
  intro x hx v hv
  obtain ⟨i,e⟩ := leafNum hx
  subst x
  exact ha i v (getNum rfl hv)

end Aperture.Pure.Oracle
