import RichDirectData
/-! Simultaneous fundamental lemma for *arbitrary* well-sorted target
syntax, including nested impredicative abstracts. -/
namespace RichGentzen.Direct
open Internal (Ren paint paint_id paint_congr Typed repaint closed close_agree paint_sub opened)
variable {k i : Nat} {Γ : List Nat} {a t : E} {K : Kind}
variable {ρ : Env k} {σ : Stack k}

theorem pushTags (u : D k i) (σ : Stack k) :
    tags (push ⟨i,u⟩ σ) = E.cons (name i u) (tags σ) := by funext j; cases j <;> rfl

theorem body (g : Inert σ) (u : D k i) {a : E}
    (h : Evidence ρ (push ⟨i,u⟩ σ) a .fm) :
    Bracket (E.plug (name i u) 0 (E.close (tags σ) 1 (paint (visible ρ) a)))
      (eval ρ (push ⟨i,u⟩ σ) a).2 := by
  rw [E.beta_close _ g,←pushTags]
  exact h

theorem fundamental (w : Ready ρ) (e : Fits Γ σ) (g : Inert σ)
    (h : OK k Γ t K) : Evidence ρ σ t K := by
  induction h generalizing σ with
  | @slot Γ j s h _ =>
    obtain ⟨v,u,b⟩ := e j s h
    refine ⟨v,u,b,?_⟩
    simp only [stamp,paint,E.close,Nat.not_lt_zero,↓reduceIte,Nat.sub_zero]; exact congrArg (fun x : Pack k => name x.1 x.2) u
  | @p Γ j s b =>
    refine ⟨ρ s j,rfl,w _ _ b,?_⟩
    exact Internal.closed (w.typed s j b) _ 0 (by simp)
  | zero b => exact ⟨E.zero,rfl,OK.zero b,rfl⟩
  | succ _ ih =>
    obtain ⟨v,u,m,b⟩ := ih e g
    refine ⟨E.succ v,?_,OK.succ m,?_⟩
    · simp only [eval,u,read_pack,data]
    · unfold stamp at *
      rw [paint,E.close,b]; rfl
  | add _ _ ih jh =>
    obtain ⟨v,u,m,b⟩ := ih e g
    obtain ⟨v',u',m',b'⟩ := jh e g
    refine ⟨E.add v v',?_,OK.add m m',?_⟩
    · simp only [eval,u,u',read_pack,data]
    · unfold stamp at *
      rw [paint,E.close,b,b']; rfl
  | mul _ _ ih jh =>
    obtain ⟨v,u,m,b⟩ := ih e g
    obtain ⟨v',u',m',b'⟩ := jh e g
    refine ⟨E.mul v v',?_,OK.mul m m',?_⟩
    · simp only [eval,u,u',read_pack,data]
    · unfold stamp at *
      rw [paint,E.close,b,b']; rfl
  | @abs Γ s a b d ih =>
    let q := E.close (tags σ) 1 (paint (visible ρ) a)
    let P := fun u : D k s => (eval ρ (push ⟨s,u⟩ σ) a).2
    have j : OK k [s] q .fm := (repaint d w.typed).close_aux [s] Γ rfl _ e.typed
    refine ⟨(E.abs s q,P),rfl,⟨.abs b j,?_⟩,rfl⟩
    intro v m
    exact (body g v (ih (e.more m) (g.more m))).beta
  | bot => exact Bracket.bot k
  | eq _ _ ih jh =>
    obtain ⟨v,u,_,b⟩ := ih e g
    obtain ⟨v',u',_,b'⟩ := jh e g
    unfold stamp at b b'
    simp only [Evidence,stamp,paint,E.close,eval,u,u',read_pack,prop,b,b']
    exact Bracket.eq k v v'
  | ap _ _ ih jh =>
    obtain ⟨v,u,m,b⟩ := ih e g
    obtain ⟨v',u',m',b'⟩ := jh e g
    unfold stamp at b b'
    simp only [Evidence,stamp,paint,E.close,eval,u,u',prop,b,b']
    rw [act]; simp only [read_pack]
    exact m.2 v' m'
  | neg _ ih => exact Bracket.not (ih e g)
  | conj _ _ ih jh => exact Bracket.and (ih e g) (jh e g)
  | @all Γ s a b _ ih =>
    have d (v : Allowed k s) := body g v.val (ih (e.more v.property) (g.more v.property))
    refine Bracket.all (α:=Allowed k s) (fun v => name s v.val)
      (fun v => v.property.tag) ?_ d
    exact fun n => ⟨⟨_,freeOK k s n b⟩,congrFun (congrFun (visible_free k) s) n⟩

theorem own (h : OK k [] a .fm) :
    Bracket a (eval (free k) (padded k) a).2 := by
  have u := fundamental (freeOK k) (Γ:=[]) (σ:=padded k) (by simp [Fits])
    (by intro j t d; rfl) h
  simp only [Evidence,stamp,visible_free,paint_id,Internal.closed h _ 0 (by simp)] at u
  exact u

#print axioms fundamental
end RichGentzen.Direct
