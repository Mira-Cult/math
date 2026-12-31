import ParameterFreeReaders.StreamPaths

namespace ParameterFreeReaders.Stream

/-- An actual labelled execution stopped immediately when the requested
draw count is attained. The labels include every private transition. -/
inductive DrawUntil (op : Op) (g : Nat → Nat) (r : Nat) :
    Config → Nat → List Nat → Config → Prop where
  | stop (c : Config) : DrawUntil op g r c r [] c
  | step {c d e q xs} : q<r → next op c (digit g c q)=some d →
      DrawUntil op g r d (consume c q) xs e →
      DrawUntil op g r c q (digit g c q::xs) e

theorem DrawUntil.le {op g r c q xs d} (h : DrawUntil op g r c q xs d) : q≤r := by
  cases h with
  | stop => exact Nat.le_refl _
  | step hlt => exact Nat.le_of_lt hlt

theorem DrawUntil.legal {op g r c q xs d} (h : DrawUntil op g r c q xs d) :
    History.Legal (LabelStep op) c xs := by
  induction h with
  | stop => trivial
  | step _ hs _ ih => exact ⟨_,next_iff.mp hs,ih⟩

theorem DrawUntil.nonempty {op g r c q xs d} (h : DrawUntil op g r c q xs d) (hq : q<r) : xs≠[] := by
  cases h with
  | stop => omega
  | step => simp

theorem Path.until {op g c d q r} (h : Path op g c q d r) {k}
    (hq : q≤k) (hk : k≤r) : ∃ xs e, DrawUntil op g k c q xs e := by
  induction h with
  | refl c q =>
    have e : k=q := by omega
    subst k
    exact ⟨[],c,.stop c⟩
  | @step c d e q r hs hp ih =>
    by_cases hq' : q=k
    · subst k
      exact ⟨[],c,.stop c⟩
    · have hbound : consume c q≤k := Nat.le_trans (consumeBound c q) (by omega)
      obtain ⟨xs,f,hf⟩ := ih hbound hk
      exact ⟨_,f,.step (by omega) hs hf⟩

theorem digitAgree {g h : Nat → Nat} {c q r} (ha : ∀ i<r,g i=h i) (hq : q<r) :
    digit g c q=digit h c q := by
  unfold digit
  split
  · exact ha q hq
  · rfl

/-- The stopped history depends only on its consumed replies, not
on the arbitrarily chosen infinite extension of that reply sequence. -/
theorem DrawUntil.unique {op g h r c q xs d ys e}
    (hx : DrawUntil op g r c q xs d)
    (hy : DrawUntil op h r c q ys e)
    (hag : ∀ i<r,g i=h i) : xs=ys ∧ d=e := by
  induction hx generalizing ys e with
  | stop c =>
    cases hy with
    | stop => exact ⟨rfl,rfl⟩
    | step hlt => omega
  | @step c c' d q xs hq hs hp ih =>
    cases hy with
    | stop => omega
    | step hlt hs' hp' =>
      have hd := digitAgree hag hq (c:=c)
      rw [← hd,hs] at hs'
      cases hs'
      obtain ⟨hxs,he⟩ := ih hp'
      exact ⟨by rw [hd,hxs],he⟩

theorem DrawUntil.split {op g r c q xs d} (h : DrawUntil op g r c q xs d) {k}
    (hq : q≤k) (hk : k≤r) :
    ∃ as bs e, xs=as++bs ∧ DrawUntil op g k c q as e ∧ DrawUntil op g r e k bs d := by
  induction h with
  | stop c =>
    have e : k=r := by omega
    subst k
    exact ⟨[],[],c,rfl,.stop c,.stop c⟩
  | @step c d e q xs hlt hs hp ih =>
    by_cases hq' : q=k
    · subst k
      exact ⟨[],_,c,rfl,.stop c,.step hlt hs hp⟩
    · have hq'' : consume c q≤k := Nat.le_trans (consumeBound c q) (by omega)
      obtain ⟨as,bs,f,he,ha,hb⟩ := ih hq''
      exact ⟨digit g c q::as,bs,f,by simp [he],.step (by omega) hs ha,hb⟩

#print axioms DrawUntil.unique
#print axioms DrawUntil.split

end ParameterFreeReaders.Stream
