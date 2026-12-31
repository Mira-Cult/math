import ParameterFreeReaders.BuchholzIDStructure

namespace ParameterFreeReaders.Buchholz.ID

open ParameterFreeReaders.Buchholz

theorem Proof.identityDegree (p : Formula) : (Proof.identity p).degree=0 := by
  induction p <;> simp [Proof.identity,Proof.degree, *]

theorem Proof.inductionDegree (F : Formula) (n : Nat) : (Proof.inductionProof F n).degree=0 := by
  induction n with
  | zero => exact identityDegree _
  | succ n ih => simp [Proof.inductionProof,Proof.degree,ih,identityDegree]

/-- Stronger degree bound: a genuine high input needs only the numeric
degree bound, not its full formula/validity class. This lets the degree
induction use the actual collapsed high index without circular G/I. -/
def Exposure.childDegree (m : Nat) : Exposure → Prop
  | .ax _ => True
  | .rep q => q.degree≤m
  | .ordinary _ p => ∀ n q,p n=some q → q.degree≤m
  | .high _ _ s _ p => s.degree≤m ∧ ∀ q,q.degree≤m → (p q).degree≤m

theorem Exposure.childDegreeMono (e : Exposure) {m n : Nat} (hm : m≤n)
    (h : e.childDegree m)
    (hh : match e with | .high _ _ _ _ p => ∀ q,q.degree≤n → (p q).degree≤n | _ => True) :
    e.childDegree n := by
  cases e with
  | ax => trivial
  | rep => exact Nat.le_trans h hm
  | ordinary r p => intro i q hq; exact Nat.le_trans (h i q hq) hm
  | high => exact ⟨Nat.le_trans h.1 hm,hh⟩

theorem Exposure.childDegreeMap (e : Exposure) (f : Proof → Proof)
    {m n : Nat} (h : e.childDegree m) (hm : n≤m)
    (hf : ∀ q,q.degree≤m → (f q).degree≤n) :
    (e.mapTerms f).childDegree n := by
  cases e with
  | ax => trivial
  | rep q => exact hf q h
  | ordinary r p =>
    intro i q hq
    change (p i).map f=some q at hq
    cases hp : p i with
    | none => simp [hp] at hq
    | some r =>
      have he : f r=q := by simpa [hp] using hq
      subst q
      exact hf r (h i r hp)
  | high μ atom s E p =>
    exact ⟨hf s h.1,fun q hq=>hf (p q) (h.2 q (Nat.le_trans hq hm))⟩

theorem Exposure.childDegreeInvert (e : Exposure) (C : Formula) (n m : Nat)
    (h : e.childDegree m) : (e.invert C n).childDegree m := by
  cases e with
  | ordinary r p =>
    cases hi : (r.Jchoose C n).bind p with
    | none =>
      simpa [invert,hi] using childDegreeMap (Exposure.ordinary r p) (Proof.J C n) h
        (Nat.le_refl m) (fun q h=>h)
    | some q =>
      let k := (r.Jchoose C n).getD 0
      have hk : p k=some q := by
        cases hs : r.Jchoose C n with
        | none => simp [hs] at hi
        | some a => simpa [k,hs] using hi
      simpa [invert,hi,childDegree,Proof.degree] using h k q hk
  | ax => trivial
  | rep | high => exact childDegreeMap _ _ h (Nat.le_refl m) (fun q h=>h)

theorem Exposure.childDegreeReduce (e : Exposure) (C : Formula) (x : Proof) (m : Nat)
    (h : e.childDegree m) (hC : C.rank≤m) (hx : x.degree≤m) :
    (e.reduce C x).childDegree m := by
  cases e with
  | ax Γ =>
    cases hw : (Exposure.ax Γ).principalAx C <;> simp [reduce,hw,childDegree,hx]
  | rep | high =>
    exact childDegreeMap _ _ h (Nat.le_refl m) (fun q hq=>by
      change max C.rank (max x.degree q.degree)≤m
      omega)
  | ordinary r p =>
    cases hi : ((Exposure.ordinary r p).Rchoose C).bind p with
    | none =>
      simp only [reduce,hi]
      exact childDegreeMap _ _ h (Nat.le_refl m) (fun q hq=>by
        change max C.rank (max x.degree q.degree)≤m
        omega)
    | some q =>
      let k := ((Exposure.ordinary r p).Rchoose C).getD 0
      have hk : p k=some q := by
        cases hs : (Exposure.ordinary r p).Rchoose C with
        | none => simp [hs] at hi
        | some n => simpa [k,hs] using hi
      have hq := h k q hk
      simp only [reduce,hi,childDegree]
      have hR : (Proof.R C x q).degree≤m := by
        change max C.rank (max x.degree q.degree)≤m
        omega
      intro n q' hn
      cases hswap : (C.conjunct ((Exposure.ordinary r p).Rinvert C)).swapCut
      · rw [hswap] at hn
        cases n with
        | zero =>
          have he : Proof.J C ((Exposure.ordinary r p).Rinvert C) x=q' := Option.some.inj hn
          subst q'; exact hx
        | succ n =>
          cases n with
          | zero =>
            have he : Proof.R C x q=q' := Option.some.inj hn
            subst q'; exact hR
          | succ n => cases hn
      · rw [hswap] at hn
        cases n with
        | zero =>
          have he : Proof.R C x q=q' := Option.some.inj hn
          subst q'; exact hR
        | succ n =>
          cases n with
          | zero =>
            have he : Proof.J C ((Exposure.ordinary r p).Rinvert C) x=q' := Option.some.inj hn
            subst q'; exact hx
          | succ n => cases hn

theorem Exposure.childDegreeDegreeReduce (e : Exposure) (m : Nat)
    (h : e.childDegree m) (hc : e.cutChildren) (hd : e.degree≤m) :
    e.degreeReduce.childDegree (m-1) := by
  by_cases he : e.complex
  · cases e with
    | ax | rep | high => cases he
    | ordinary r p =>
      have hr : r.complex=true := he
      cases r with
      | cut C =>
        obtain ⟨x,y,hx,hy⟩ := hc
        have hx' := h 0 x hx
        have hy' := h 1 y hy
        have hC : C.rank+1≤m := by simpa [degree,complex,cutFormula,OrdinaryRule.cutFormula,hr] using hd
        simp [degreeReduce,complex,hr,hx,hy,childDegree,Proof.degree,OrdinaryRule.cutFormula]
        omega
      | _ => cases hr
  · have eq : e.degreeReduce=e.mapTerms Proof.E := by simp [degreeReduce,he]
    rw [eq]
    exact childDegreeMap _ _ h (by omega) (fun q hq=>by
      change q.degree-1≤m-1
      omega)

theorem Exposure.childDegreeCollapse (e : Exposure) (σ m : Nat)
    (h : e.childDegree m) : (e.collapse σ).childDegree m := by
  cases e with
  | ax => trivial
  | rep | ordinary => exact childDegreeMap _ _ h (Nat.le_refl m) (fun q h=>h)
  | high μ atom s eligible p =>
    by_cases hs : μ<σ
    · simp only [collapse,hs,↓reduceIte,childDegree,Proof.degree]
      exact h
    · simp only [collapse,hs,↓reduceIte,childDegree,Proof.degree]
      exact h.2 (.D μ s) h.1

theorem Exposure.childDegreeSubstitute (B : Bank) (c : ReplaceContext) (e : Exposure) (m : Nat)
    (h : e.childDegree m) : (e.substitute B c).childDegree m := by
  cases e with
  | ax => trivial
  | rep | high => exact childDegreeMap _ _ h (Nat.le_refl m) (fun q h=>h)
  | ordinary r p =>
    have mapped : ∀ n q,
        (p n).map (r.childContext B c n).wrap=some q → q.degree≤m := by
      intro n q hq
      cases hp : p n with
      | none => simp [hp] at hq
      | some u =>
        have eq : (r.childContext B c n).wrap u=q := by simpa [hp] using hq
        subst q
        exact h n u hp
    by_cases hp : r.principalClosure c
    · cases r with
      | closure i t =>
        cases hq : p 0 with
        | none =>
          simp only [substitute,hp,↓reduceIte,hq,childDegree]
          exact mapped
        | some q =>
          have hd := h 0 q hq
          simp only [substitute,hp,↓reduceIte,hq,childDegree]
          intro n u hu
          cases n with
          | zero =>
            have eq := Option.some.inj hu
            subst u
            simp [closureConj,Proof.degree,ReplaceContext.wrap,Proof.identityDegree,hd]
          | succ n => cases hu
      | _ => cases hp
    · simp only [substitute,hp,childDegree]
      exact mapped

/-- Actual child degree preservation, even on raw finite source terms.
The high input guard is its incoming numerical degree; no sequent
validity or assumed ordinal bound is used. -/
theorem Proof.exposeChildDegreeBound (B : Bank) (truth : Nat → List Nat → Bool) (h : Proof)
    (m : Nat) (hm : h.degree≤m) : (h.expose B truth).childDegree m := by
  induction h generalizing m with
  | ax => trivial
  | conj A C x y ix iy =>
    intro n q hq
    cases n with
    | zero =>
      have e : x=q := Option.some.inj hq
      subst q; exact Nat.le_trans (Nat.le_max_left _ _) hm
    | succ n =>
      cases n with
      | zero =>
        have e : y=q := Option.some.inj hq
        subst q; exact Nat.le_trans (Nat.le_max_right _ _) hm
      | succ n => cases hq
  | disj A C right h ih | ex A t h ih | closure i t h ih =>
    intro n q hq
    cases n with
    | zero => have e : h=q := Option.some.inj hq; subst q; exact hm
    | succ n => cases hq
  | all A h ih =>
    intro n q hq
    have e : h.subst (argSub (.num n))=q := Option.some.inj hq
    subst q; rw [Proof.degree_subst]; exact hm
  | ind F t => rw [Proof.expose,Exposure.childDegree,Proof.inductionDegree]; exact Nat.zero_le _
  | least i F t => exact ⟨Nat.zero_le _,fun q h=>h⟩
  | J C n h ih => exact Exposure.childDegreeInvert _ C n _ (ih _ hm)
  | R C x y ix iy =>
    have hC : C.rank≤m := Nat.le_trans (Nat.le_max_left _ _) hm
    have hx : x.degree≤m := Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) hm
    have hy : y.degree≤m := Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) hm
    cases hc : C.isArithmetic
    · simp only [Proof.expose,hc,Bool.false_eq_true,↓reduceIte]
      exact Exposure.childDegreeReduce _ C x _ (iy _ hy) hC hx
    · simp only [Proof.expose,hc,↓reduceIte,Exposure.childDegree]
      intro n q hq
      cases n with
      | zero =>
        have e : x=q := Option.some.inj hq
        subst q
        exact hx
      | succ n =>
        cases n with
        | zero =>
          have e : y=q := Option.some.inj hq
          subst q
          exact hy
        | succ n => cases hq
  | E h ih =>
    have hm' : h.degree≤m+1 := by change h.degree-1≤m at hm; omega
    have hd := Nat.le_trans (Proof.exposeDegreeLE B truth h) hm'
    simpa [Proof.expose] using Exposure.childDegreeDegreeReduce _ (m+1) (ih _ hm')
      (Proof.exposeCutChildren B truth h) hd
  | S i F Pi h ih => exact Exposure.childDegreeSubstitute _ _ _ _ (ih _ hm)
  | D σ h ih => exact Exposure.childDegreeCollapse _ _ _ (ih _ hm)

theorem Proof.exposeChildDegree (B : Bank) (truth : Nat → List Nat → Bool) (h : Proof) :
    (h.expose B truth).childDegree h.degree :=
  exposeChildDegreeBound B truth h h.degree (Nat.le_refl _)

#print axioms Proof.exposeChildDegree

end ParameterFreeReaders.Buchholz.ID
