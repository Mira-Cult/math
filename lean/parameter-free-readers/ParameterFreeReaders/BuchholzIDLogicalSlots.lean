import ParameterFreeReaders.BuchholzIDLogicalCollapse

namespace ParameterFreeReaders.Buchholz.ID

/-- Every premise index of an ordinary exposed inference is available.
Universal inferences have all numeral indices, not just index zero. -/
def OrdinaryRule.accepts : OrdinaryRule → Nat → Prop
  | .all _,_ => True
  | .conj ..,n | .cut _,n => n<2
  | _,n => n=0

def Exposure.complete : Exposure → Prop
  | .ordinary r p => ∀ n,r.accepts n → ∃ q,p n=some q
  | _ => True

theorem Exposure.completeMap (e : Exposure) (f : Proof → Proof) (h : e.complete) :
    (e.mapTerms f).complete := by
  cases e with
  | ordinary r p =>
    intro n hn
    obtain ⟨q,hq⟩ := h n hn
    exact ⟨f q,by simp [hq]⟩
  | _ => trivial

theorem OrdinaryRule.replaceAccepts (r : OrdinaryRule) (c : ReplaceContext) (n : Nat) :
    (r.replace c).accepts n ↔ r.accepts n := by
  cases r <;> unfold OrdinaryRule.replace <;> split <;> rfl

theorem Exposure.completeSubstitute (e : Exposure) (B : Bank) (c : ReplaceContext) (h : e.complete) :
    (e.substitute B c).complete := by
  cases e with
  | ordinary r p =>
    cases hr : r.principalClosure c
    · simp only [substitute,hr,complete]
      intro n hn
      obtain ⟨q,hq⟩ := h n ((r.replaceAccepts c n).mp hn)
      exact ⟨(r.childContext B c n).wrap q,by simp [hq]⟩
    · cases r with
      | closure i t =>
        obtain ⟨q,hq⟩ := h 0 rfl
        simp only [substitute,hr,↓reduceIte,hq,complete]
        intro n hn
        change n=0 at hn
        subst n
        exact ⟨_,rfl⟩
      | _ => cases hr
  | _ => trivial

open Exposure

theorem Proof.exposeComplete (B : Bank) (truth : Nat → List Nat → Bool) (h : Proof) :
    (h.expose B truth).complete := by
  induction h with
  | ax | ind | least => trivial
  | conj A C x y ix iy =>
    intro n hn
    change n<2 at hn
    have h : n=0 ∨ n=1 := by omega
    rcases h with rfl|rfl <;> exact ⟨_,rfl⟩
  | disj A C r h ih | ex A t h ih | closure i t h ih =>
    intro n hn
    change n=0 at hn
    subst n
    exact ⟨_,rfl⟩
  | all A h ih => intro n _; exact ⟨_,rfl⟩
  | J C n h ih =>
    change ((h.expose B truth).invert C n).complete
    cases he : h.expose B truth with
    | ordinary r p =>
      rw [he] at ih
      cases hr : (r.Jchoose C n).bind p with
      | none => simpa [invert,hr] using completeMap (.ordinary r p) (Proof.J C n) ih
      | some q => simp [invert,hr,complete]
    | _ => trivial
  | R C x y ix iy =>
    cases har : C.isArithmetic
    · simp only [Proof.expose,har,Bool.false_eq_true,↓reduceIte]
      cases he : y.expose B truth with
      | ordinary r p =>
        rw [he] at iy
        cases hr : ((Exposure.ordinary r p).Rchoose C).bind p with
        | none => simpa [reduce,hr] using completeMap (.ordinary r p) (Proof.R C x) iy
        | some q =>
          simp only [reduce,hr,complete]
          intro n hn
          change n<2 at hn
          have h : n=0 ∨ n=1 := by omega
          cases hs : (C.conjunct ((Exposure.ordinary r p).Rinvert C)).swapCut
          · rcases h with rfl|rfl
            · exact ⟨.J C ((Exposure.ordinary r p).Rinvert C) x,rfl⟩
            · exact ⟨.R C x q,rfl⟩
          · rcases h with rfl|rfl
            · exact ⟨.R C x q,rfl⟩
            · exact ⟨.J C ((Exposure.ordinary r p).Rinvert C) x,rfl⟩
      | ax Γ => cases hp : (Exposure.ax Γ).principalAx C <;> simp [reduce,hp,complete]
      | rep | high => trivial
    · simp only [Proof.expose,har,↓reduceIte,complete]
      intro n hn
      change n<2 at hn
      have h : n=0 ∨ n=1 := by omega
      rcases h with rfl|rfl <;> exact ⟨_,rfl⟩
  | E h ih =>
    change (h.expose B truth).degreeReduce.complete
    cases he : h.expose B truth with
    | ordinary r p =>
      rw [he] at ih
      by_cases hc : r.complex=true
      · cases r with
        | cut C =>
          obtain ⟨x,hx⟩ := ih 0 (by exact (by decide : 0<2))
          obtain ⟨y,hy⟩ := ih 1 (by exact (by decide : 1<2))
          simp [degreeReduce,Exposure.complex,hc,hx,hy,complete]
        | _ => cases hc
      · simpa [degreeReduce,Exposure.complex,hc] using completeMap (.ordinary r p) Proof.E ih
    | _ => trivial
  | D i h ih =>
    change ((h.expose B truth).collapse i).complete
    cases he : h.expose B truth with
    | ordinary r p =>
      rw [he] at ih
      exact completeMap (.ordinary r p) (Proof.D i) ih
    | high j a s E p => by_cases hji : j<i <;> simp [collapse,hji,complete]
    | _ => trivial
  | S i F Pi h ih => exact completeSubstitute _ B ⟨i,F,Pi⟩ ih

#print axioms Proof.exposeComplete

end ParameterFreeReaders.Buchholz.ID
