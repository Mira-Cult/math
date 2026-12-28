import ArithmeticCalculus.Embedding

/-! Shared target-scope proof declarations, elaborated separately in the
specified semantic carrier namespace. The selected common Internal
operations are target syntax/renaming lemmas, not the carrier D, Env,
Stack, Evidence, Bracket or eval. The intentional public declaration
names use Lean's unhygienic declaration-macro pattern. -/
set_option hygiene false in
macro "declare_target_bracket " ns:ident : command => `(
namespace $ns
open RichGentzen.Internal (Ren paint paint_id paint_congr Typed repaint closed close_agree paint_sub opened)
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
    exact RichGentzen.Internal.closed (w.typed s j b) _ 0 (by simp)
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
  simp only [Evidence,stamp,visible_free,paint_id,RichGentzen.Internal.closed h _ 0 (by simp)] at u
  exact u

end $ns
)

set_option hygiene false in
macro "declare_target_substitution " ns:ident : command => `(
namespace $ns
open RichGentzen.Internal (Ren paint paint_id paint_congr Typed repaint closed close_agree paint_sub opened)
variable {k i : Nat} {Γ : List Nat} {a t : E} {K : Kind}
variable {ρ η : Env k} {σ τ ζ : Stack k}

theorem localNames (t : E) (σ : Stack k)
    (w : ∀ s i, i < t.roof → ρ s i = η s i) : eval ρ σ t = eval η σ t := by
  induction t generalizing σ with
  | slot | zero | bot => rfl
  | p s i => simp only [eval,w _ i (Nat.lt_succ_self _)]
  | succ _ ih | neg _ ih | all _ _ ih => simp only [eval,ih _ w]
  | abs i a ih =>
    have s := paint_congr (r:=visible ρ) (q:=visible η) a
      (fun s i b => congrArg (name s) (w s i b))
    simp only [eval,ih _ w,s]
  | add _ _ ih jh | mul _ _ ih jh | eq _ _ ih jh | ap _ _ ih jh | conj _ _ ih jh =>
    simp only [E.roof] at w
    have u := ih σ (fun s i g => w s i (Nat.lt_of_lt_of_le g (Nat.le_max_left _ _)))
    have v := jh σ (fun s i g => w s i (Nat.lt_of_lt_of_le g (Nat.le_max_right _ _)))
    simp only [eval,u,v]

theorem localSlots (r : Ready ρ) (h : OK k Γ t K)
    (w : ∀ j, j < Γ.length → σ j = τ j) : eval ρ σ t = eval ρ τ t := by
  induction h generalizing σ τ with
  | slot g _ => simp only [eval,w _ (List.getElem?_eq_some_iff.mp g).choose]
  | p | zero | bot => rfl
  | succ _ ih | neg _ ih => simp only [eval,ih w]
  | add _ _ ih jh | mul _ _ ih jh | eq _ _ ih jh | ap _ _ ih jh | conj _ _ ih jh =>
    simp only [eval,ih w,jh w]
  | @abs Γ s a _ d ih =>
    have e (u : Pack k) : ∀ j, j < (s::Γ).length → push u σ j = push u τ j := by
      rintro (_|j) l
      · rfl
      · exact w j (Nat.lt_of_succ_lt_succ l)
    have b := close_agree (σ:=tags σ) (τ:=tags τ) (repaint d r.typed) 1
      (fun i d => congrArg (fun x : Pack k => name x.1 x.2) (w i (Nat.lt_of_succ_lt_succ d)))
    simp only [eval,ih (e _),b]
  | @all Γ s a _ _ ih =>
    have e (u : Pack k) : ∀ j, j < (s::Γ).length → push u σ j = push u τ j := by
      rintro (_|j) l
      · rfl
      · exact w j (Nat.lt_of_succ_lt_succ l)
    simp only [eval,ih (e _)]

theorem value (r : Ready ρ) (σ : Stack k) (ht : OK k [] t (.obj i)) :
    ∃ v, (eval ρ σ t).1 = ⟨i,v⟩ ∧ OKD k i v ∧ paint (visible ρ) t = name i v := by
  have v := fundamental r (Γ:=[]) (σ:=padded k) (by simp [Fits])
    (by intro j t d; rfl) ht
  simp only [Evidence,stamp,RichGentzen.Internal.closed (repaint ht r.typed) _ 0 (by simp)] at v
  rw [localSlots r ht (σ:=σ) (τ:=padded k) (by simp)]
  exact v

theorem asData (h : OK k [] t (.obj i)) : eval ρ σ t = data (eval ρ σ t).1 := by
  cases h <;> rfl

theorem replace (r : Ready ρ) (h : OK k Γ a K) (ht : OK k [] t (.obj i))
    (d : Nat) (e : ζ d = (eval ρ σ t).1) (w : ∀ j, j ≠ d → ζ j = τ j) :
    eval ρ τ (E.plug t d a) = eval ρ ζ a := by
  induction h generalizing τ ζ d with
  | @slot Γ j s _ _ =>
    by_cases u : j = d
    · subst j
      simp only [E.plug,↓reduceIte,eval,e,localSlots r ht (σ:=τ) (τ:=σ) (by simp)]
      exact asData ht
    · simp only [E.plug,u,↓reduceIte,eval,w j u]
  | p | zero | bot => rfl
  | succ _ ih | neg _ ih => simp only [E.plug,eval,ih d e w]
  | add _ _ ih jh | mul _ _ ih jh | eq _ _ ih jh | ap _ _ ih jh | conj _ _ ih jh =>
    simp only [E.plug,eval,ih d e w,jh d e w]
  | abs _ b ih =>
    have g (u : Pack k) : ∀ j, j ≠ d+1 → push u ζ j = push u τ j := by
      rintro (_|j) l
      · rfl
      · exact w j (by omega)
    have q : tags ζ d = paint (visible ρ) t := by
      obtain ⟨v,z,_,p⟩ := value r σ ht
      exact (congrArg (fun x : Pack k => name x.1 x.2) (e.trans z)).trans p.symm
    have l := paint_sub (σ:=tags τ) r.typed b ht d 1 q
      (fun j u => congrArg (fun x : Pack k => name x.1 x.2) (w j u))
    simp only [E.plug,eval,l,ih (d+1) e (g _)]
  | all _ _ ih =>
    have g (u : Pack k) : ∀ j, j ≠ d+1 → push u ζ j = push u τ j := by
      rintro (_|j) l
      · rfl
      · exact w j (by omega)
    simp only [E.plug,eval,ih (d+1) e (g _)]

theorem instanceAt (r : Ready ρ) (σ : Stack k) (ha : OK k [i] a .fm)
    (ht : OK k [] t (.obj i)) :
    eval ρ σ (E.plug t 0 a) = eval ρ (push (eval ρ σ t).1 σ) a := by
  apply Eq.trans (replace r ha ht (τ:=σ)
    (ζ:=fun j => if j = 0 then (eval ρ σ t).1 else σ j) 0 rfl (fun i h => ite_eq_right h))
  apply localSlots r ha
  rintro (_|j) h
  · rfl
  · simp at h

theorem beta (r : Ready ρ) (σ : Stack k) (h : OK k [] (.ap (.abs i a) t) .fm) :
    OK k [] (E.plug t 0 a) .fm ∧
    (eval ρ σ (.ap (.abs i a) t)).2 = (eval ρ σ (E.plug t 0 a)).2 := by
  cases h with
  | ap w u =>
    cases w with
    | abs _ b =>
      refine ⟨opened b u,?_⟩
      obtain ⟨v,q,_⟩ := value r σ u
      rw [instanceAt r σ b u,eval,q,act,eval]
      simp only [data,prop,read,↓reduceDIte]

end $ns
)
