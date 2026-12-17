import RichDirectBracket
/-! Opening commuting with evaluation. The abstraction case simultaneously
transports captured syntax and its action on arbitrary lower objects. -/
namespace RichGentzen.Direct
open Internal (Ren paint paint_id paint_congr Typed repaint closed close_agree paint_sub opened)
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
  simp only [Evidence,stamp,Internal.closed (repaint ht r.typed) _ 0 (by simp)] at v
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

#print axioms instanceAt
#print axioms beta
end RichGentzen.Direct
