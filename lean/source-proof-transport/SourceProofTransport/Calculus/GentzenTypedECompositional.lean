import GradedClocks.Internal.ApertureTierOracle

/-! Compositional addressed CBV normalization at one fixed answer
candidate, and a separate bounded rank law for serial renewal. -/
namespace Aperture.Tier.GentzenTypedECompositional
open Aperture.Pure.Oracle (E Data Dialogue Eval Job Total Has Run)
open Aperture.Pure (extend)

abbrev Env := Aperture.Pure.Oracle.Env
abbrev Candidate := Data → Prop

def Fn (A B : Candidate) : Candidate :=
  fun f => ∀ x, A x → Total (.invoke f x) B

def Cmd (A R : Candidate) := Fn (Fn A R) R
def ProdC (A B R : Candidate) := Fn (Fn A (Fn B R)) R
def SumC (A B R : Candidate) := Fn (Fn A R) (Fn (Fn B R) R)

abbrev V := Native.Ask.Meaning

theorem source_fundamental {g Γ e a α ρ}
    (typed : Native.Ask.Check g Γ e a) (env : Native.Ask.Matches α Γ ρ) :
    Total (.run e ρ) (V α a) :=
  typed.total env

theorem source_every_stream {g Γ e a α ρ}
    (typed : Native.Ask.Check g Γ e a) (env : Native.Ask.Matches α Γ ρ)
    (oracle : Aperture.Descent.Stream) :
    ∃ x, Run oracle (.run e ρ) x ∧ V α a x := by
  obtain ⟨t,h,ok⟩ := source_fundamental typed env
  exact ⟨_, h.runOn oracle, ok _ (Aperture.Pure.Oracle.reached oracle t)⟩

theorem with_value {A B : Candidate} {ρ : Env} {m b : E}
    (head : Total (.run m ρ) A)
    (body : ∀ x, A x → Total (.run b (extend x ρ)) B) :
    Total (.run (.bind m b) ρ) B :=
  head.chain (f := fun x => .run b (extend x ρ)) body Eval.bind

/-- The second application is to the actual first return, not a matching
printed value or to an independently selected continuation. -/
theorem with_argument {A B : Candidate} {f a : Data} (hf : Fn A B f) (ha : A a) :
    Total (.invoke f a) B := hf a ha

theorem product_intro {A B R : Candidate} {ρ : Env} {i j : Nat}
    (left : A (ρ i)) (right : B (ρ j)) :
    ProdC A B R (.clos (.bind (.call 0 (i+1)) (.call 0 (j+2))) ρ) := by
  intro k hk
  apply Total.map (rule := Eval.beta) (inc := fun _ e => e)
  apply with_value
  · exact (hk (ρ i) left).map (Eval.call (ρ:=extend k ρ) (i:=0) (j:=i+1)) (fun _ e => e)
  · intro f hf
    exact (hf (ρ j) right).map (Eval.call (ρ:=extend f (extend k ρ)) (i:=0) (j:=j+2)) (fun _ e => e)

theorem sum_left {A B R : Candidate} {ρ : Env} {i : Nat} (hx : A (ρ i)) :
    SumC A B R (.clos (.lam (.call 1 (i+2))) ρ) := by
  intro k hk
  apply Total.leaf (.beta .lam)
  intro r hr
  exact ((hk (ρ i) hx).map (Eval.call (ρ:=extend r (extend k ρ)) (i:=1) (j:=i+2)) (fun _ e => e)).map Eval.beta (fun _ e => e)

theorem sum_right {A B R : Candidate} {ρ : Env} {i : Nat} (hx : B (ρ i)) :
    SumC A B R (.clos (.lam (.call 0 (i+2))) ρ) := by
  intro k hk
  apply Total.leaf (.beta .lam)
  intro r hr
  exact ((hr (ρ i) hx).map (Eval.call (ρ:=extend r (extend k ρ)) (i:=0) (j:=i+2)) (fun _ e => e)).map Eval.beta (fun _ e => e)

theorem named_case {A B R : Candidate} {ρ : Env} {s l r : Nat}
    (hs : SumC A B R (ρ s)) (hl : Fn A R (ρ l)) (hr : Fn B R (ρ r)) :
    Total (.run (.bind (.call s l) (.call 0 (r+1))) ρ) R :=
  with_value ((hs (ρ l) hl).map (Eval.call (ρ:=ρ) (i:=s) (j:=l)) (fun _ e => e))
    (fun t ht => (ht (ρ r) hr).map (Eval.call (ρ:=extend t ρ) (i:=0) (j:=r+1)) (fun _ e => e))

def returnCode (i : Nat) : E := .call 0 (i+1)
def bindFrameBody : E := .bind (.call 2 0) (.call 0 2)
def bindFrame : E := .bind (.lam bindFrameBody) (.call 3 0)

theorem delimited_return {A R : Candidate} {ρ : Env} {i : Nat}
    (ha : A (ρ i)) : Cmd A R (.clos (returnCode i) ρ) := by
  intro k hk
  exact ((hk (ρ i) ha).map (Eval.call (ρ:=extend k ρ) (i:=0) (j:=i+1)) (fun _ e => e)).map Eval.beta (fun _ e => e)

/-- Monadic composition at a delimited fixed answer, with exact saved
continuation. In the adapter body the pool is a,k,f,c plus old captures;
after f(a) the actual k remains at slot 2. -/
theorem delimited_bind {A B R : Candidate} {ρ : Env} {c f k : Data}
    (hc : Cmd A R c) (hf : Fn A (Cmd B R) f) (hk : Fn B R k) :
    Total (.run bindFrame (extend k (extend f (extend c ρ)))) R := by
  let l := extend k (extend f (extend c ρ))
  have receiver : Fn A R (.clos bindFrameBody l) := by
    intro a ha
    apply Total.map (rule:=Eval.beta) (inc:=fun _ e => e)
    apply with_value
    · exact (hf a ha).map (Eval.call (ρ:=extend a l) (i:=2) (j:=0)) (fun _ e => e)
    · intro d hd
      exact (hd k hk).map (Eval.call (ρ:=extend d (extend a l)) (i:=0) (j:=2)) (fun _ e => e)
  exact with_value (Total.leaf Eval.lam receiver)
    (fun h hh => (hc h hh).map (Eval.call (ρ:=extend h l) (i:=3) (j:=0)) (fun _ e => e))

theorem delimited_reset {R : Candidate} {ρ : Env} {c : Data}
    (hc : Cmd R R c) : Total (.invoke c (.clos (.ret 0) ρ)) R :=
  hc _ (fun _a ha => Total.leaf (.beta .ret) ha)

/-- Each phase has the actual previous intermediate result. Neither an
eager re-evaluation nor an arbitrary rewrite order appears in this proof. -/
theorem indexed_iterates {P : Candidate} {h z : Data}
    (hz : P z) (hh : ∀ i, Total (.invoke h (.num i)) (Fn P P)) (n : Nat) :
    Total (.iter z h n) P := by
  induction n with
  | zero => exact Total.leaf .base hz
  | succ i ih =>
    apply ih.chain (f:=.advance h i) _ Eval.step
    intro x hx
    exact (hh i).chain (f:=fun f => .invoke f x) (fun f hf => hf x hx) Eval.advance

def repeatValue (f : Data) (ρ : Env) := Data.clos (.ret 1) (extend f ρ)

theorem same_closed_iterates {P : Candidate} {f z : Data} {ρ : Env}
    (hz : P z) (hf : Fn P P f) (n : Nat) :
    Total (.iter z (repeatValue f ρ) n) P :=
  indexed_iterates hz (fun i => Total.leaf
    (show Eval (.invoke (repeatValue f ρ) (.num i)) (.leaf f) from .beta .ret) hf) n

theorem typed_iterates {g Γ e a α ρ x}
    (typed : Native.Ask.Check g Γ e (.arr a a)) (matched : Native.Ask.Matches α Γ ρ)
    (hx : V α a x) (n : Nat) :
    ∃ t, Eval (.run e ρ) t ∧
      ∀ f, Has f t → Total (.iter x (repeatValue f ρ) n) (V α a) := by
  obtain ⟨t,he,rel⟩ := typed.total matched
  exact ⟨t,he,fun f hf => same_closed_iterates hx (rel f hf) n⟩

/-- Uniform local rank available at each actual entered invocation. This
is not obtained from logical reducibility or the type grade alone. -/
structure LocalRank (X O : Type) where
  run : X → X → Prop
  order : O → O → Prop
  wf : WellFounded order
  rank : X → O
  decreases : ∀ {later now}, run later now → order (rank later) (rank now)

/-- Across calls the future-call counter strictly decreases; within
one call the same local rank falls. Later calls may pick larger local
anchors but remain in the same common rank domain. -/
def SerialMove {X : Type} (rel : X → X → Prop) (later now : Nat × X) : Prop :=
  later.1 < now.1 ∨ later.1 = now.1 ∧ rel later.2 now.2

theorem uniform_serial {X O : Type} (d : LocalRank X O) :
    WellFounded (SerialMove d.run) := by
  let lower : WellFoundedRelation O := ⟨d.order,d.wf⟩
  refine Subrelation.wf ?_ (InvImage.wf (fun s : Nat × X => (s.1,d.rank s.2))
    (Prod.lex Nat.lt_wfRel lower).wf)
  intro x y h
  apply Prod.lex_def.mpr
  rcases h with advance | ⟨same,step⟩
  · exact Or.inl advance
  · exact Or.inr ⟨same,d.decreases step⟩

#print axioms source_fundamental
#print axioms delimited_bind
#print axioms typed_iterates
#print axioms uniform_serial

end Aperture.Tier.GentzenTypedECompositional
