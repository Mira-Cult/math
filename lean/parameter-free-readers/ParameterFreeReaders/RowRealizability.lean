
import ParameterFreeReaders.RowReaders

namespace ParameterFreeReaders.RowRealizability

/-! Deterministic addressed computations. Addressed oracle access is a
fixed total operation of Op; draw is absent at this intermediate
stage. Chronological conversion is a later compilation theorem.
The evaluation relation is on actual runtime values and environments. -/
mutual
inductive Eval (op : Op) : Term → List Value → Value → Prop where
  | var {i e v} : e[i]?=some v → Eval op (.var i) e v
  | num {n e} : Eval op (.num n) e (.num n)
  | lam {t e} : Eval op (.lam t) e (.lam t e)
  | gen {t e} : Eval op (.gen t) e (.poly t e)
  | app {f x e v a w} : Eval op f e v → Eval op x e a →
      Apply op v a w → Eval op (.app f x) e w
  | spec {t e b ρ v} : Eval op t e (.poly b ρ) → Eval op b ρ v →
      Eval op (.spec t) e v
  | recur {n z s e k a f v} : Eval op n e (.num k) →
      Eval op z e a → Eval op s e f → Iterate op f 0 k a v →
      Eval op (.recur n z s) e v
  | prim {c t u e a b} : Eval op t e (.num a) → Eval op u e (.num b) →
      Eval op (.prim c t u) e (.num (op c a b))

inductive Apply (op : Op) : Value → Value → Value → Prop where
  | beta {t e a v} : Eval op t (a::e) v → Apply op (.lam t e) a v

inductive Iterate (op : Op) : Value → Nat → Nat → Value → Value → Prop where
  | zero {f i z} : Iterate op f i 0 z z
  | succ {f i n z g a v} : Apply op f (.num i) g → Apply op g z a →
      Iterate op f (i+1) n a v → Iterate op f i (n+1) z v
end

def RealComp (op : Op) (A : Candidate) (t : Term) (e : List Value) : Prop :=
  ∃ v, Eval op t e v ∧ A v

def Arr (op : Op) (A B : Candidate) : Candidate := fun v =>
  ∃ t e, v=.lam t e ∧ ∀ a, A a → RealComp op B t (a::e)

def NumAll (op : Op) (F : Nat → Candidate) : Candidate := fun v =>
  ∃ t e, v=.lam t e ∧ ∀ n, RealComp op (F n) t (.num n::e)

def All (op : Op) (F : (Nat → Candidate) → Candidate) : Candidate := fun v =>
  ∃ t e, v=.poly t e ∧ ∀ X, RealComp op (F X) t e

theorem applyReal {op A B f a} (hf : Arr op A B f) (ha : A a) :
    ∃ v, Apply op f a v ∧ B v := by
  obtain ⟨t,e,rfl,h⟩ := hf
  obtain ⟨v,hv,hB⟩ := h a ha
  exact ⟨v,.beta hv,hB⟩

theorem applyNum {op F f} (hf : NumAll op F f) (n : Nat) :
    ∃ v, Apply op f (.num n) v ∧ F n v := by
  obtain ⟨t,e,rfl,h⟩ := hf
  obtain ⟨v,hv,hB⟩ := h n
  exact ⟨v,.beta hv,hB⟩

theorem evalApp {op A B f x e} (hf : RealComp op (Arr op A B) f e)
    (hx : RealComp op A x e) : RealComp op B (.app f x) e := by
  obtain ⟨v,hv,hA⟩ := hf
  obtain ⟨a,ha,hx⟩ := hx
  obtain ⟨w,hw,hB⟩ := applyReal hA hx
  exact ⟨w,.app hv ha hw,hB⟩

theorem evalNumApp {op F f x e n} (hf : RealComp op (NumAll op F) f e)
    (hx : Eval op x e (.num n)) : RealComp op (F n) (.app f x) e := by
  obtain ⟨v,hv,hF⟩ := hf
  obtain ⟨w,hw,hB⟩ := applyNum hF n
  exact ⟨w,.app hv hx hw,hB⟩

theorem evalOpen {op F f e} (hf : RealComp op (All op F) f e)
    (X : Nat → Candidate) : RealComp op (F X) (.spec f) e := by
  obtain ⟨v,hv,hF⟩ := hf
  obtain ⟨t,ρ,rfl,h⟩ := hF
  obtain ⟨a,ha,hA⟩ := h X
  exact ⟨a,.spec hv ha,hA⟩

theorem evalVar {op A e i v} (h : e[i]?=some v) (hv : A v) :
    RealComp op A (.var i) e := ⟨v,.var h,hv⟩

theorem evalLam {op A B t e} (h : ∀ a, A a → RealComp op B t (a::e)) :
    RealComp op (Arr op A B) (.lam t) e := ⟨_,.lam,_,_,rfl,h⟩

theorem evalNumLam {op F t e} (h : ∀ n, RealComp op (F n) t (.num n::e)) :
    RealComp op (NumAll op F) (.lam t) e := ⟨_,.lam,_,_,rfl,h⟩

theorem evalGen {op F t e} (h : ∀ X, RealComp op (F X) t e) :
    RealComp op (All op F) (.gen t) e := ⟨_,.gen,_,_,rfl,h⟩

def J (op : Op) (R A : Candidate) : Candidate := Arr op (Arr op A R) R

def H (op : Op) (B : Nat → Candidate) (L : Nat → Nat → Candidate)
    (Y : Nat → Candidate) (v : Nat) : Candidate :=
  NumAll op (fun u => Arr op (B u) (Arr op (L u v) (Y u)))

def C (op : Op) (B : Nat → Candidate) (L : Nat → Nat → Candidate)
    (Y : Nat → Candidate) : Candidate :=
  NumAll op (fun v => Arr op (B v) (Arr op (H op B L Y v) (Y v)))

def P (op : Op) (R : Candidate) (B : Nat → Candidate) (L : Nat → Nat → Candidate)
    (v : Nat) : Candidate :=
  All op fun X => Arr op (C op B L (fun u => J op R (X u))) (J op R (X v))

def W (op : Op) (R : Candidate) (B : Nat → Candidate) (L : Nat → Nat → Candidate)
    (v : Nat) : Candidate := J op R (P op R B L v)

def Closure (op : Op) (R : Candidate) (B : Nat → Candidate) (L : Nat → Nat → Candidate) : Candidate :=
  C op B L (W op R B L)

#print axioms applyReal
#print axioms evalOpen
#print axioms evalLam

end ParameterFreeReaders.RowRealizability



namespace ParameterFreeReaders.RowRealizability
open RowReaders

/-- Semantic row closure for the exact printed term, uniformly in the
answer predicate, every indexed family at the universal, and every
closed realization of its supplied premises. -/
theorem closureRealIn (e : List Value) (op : Op) (R : Candidate) (B : Nat → Candidate)
    (L : Nat → Nat → Candidate) :
    RealComp op (Closure op R B L) closureTerm e := by
  unfold closureTerm Closure C
  apply evalNumLam
  intro v
  apply evalLam
  intro b hb
  apply evalLam
  intro h hh
  apply evalLam
  intro k hk
  apply evalApp (evalVar rfl hk)
  apply evalGen
  intro X
  apply evalLam
  intro q hq
  apply evalApp
  · apply evalApp
    · exact evalNumApp (evalVar rfl hq) (.var rfl)
    · exact evalVar rfl hb
  · apply evalNumLam
    intro u
    apply evalLam
    intro b' hb'
    apply evalLam
    intro l hl
    apply evalLam
    intro k' hk'
    apply evalApp
    · apply evalApp
      · apply evalApp
        · exact evalNumApp (evalVar rfl hh) (.var rfl)
        · exact evalVar rfl hb'
      · exact evalVar rfl hl
    · apply evalLam
      intro a ha
      apply evalApp
      · exact evalApp (evalOpen (evalVar rfl ha) X) (evalVar rfl hq)
      · exact evalVar rfl hk'

theorem closureReal (op : Op) (R : Candidate) (B : Nat → Candidate)
    (L : Nat → Nat → Candidate) :
    RealComp op (Closure op R B L) closureTerm [] :=
  closureRealIn [] op R B L

#print axioms closureReal

end ParameterFreeReaders.RowRealizability



namespace ParameterFreeReaders.RowRealizability
open RowReaders

/-- One erased stability map works uniformly at every numerical
instance of the interpreted formula family. -/
def StableAll (op : Op) (R : Candidate) (F : Nat → Candidate) : Candidate :=
  fun st => ∀ u, Arr op (J op R (F u)) (F u) st

def Leastness (op : Op) (R : Candidate) (B : Nat → Candidate)
    (L : Nat → Nat → Candidate) (F : Nat → Candidate) (v : Nat) : Candidate :=
  Arr op (StableAll op R F) (Arr op (C op B L F) (Arr op (W op R B L v) (F v)))

/-- Actual row leastness realizer. The premise is the semantic
stability map of the substituted formula, not any well-foundedness or
termination hypothesis. The universally quantified family F may
contain previous rows. -/
theorem leastnessRealIn (e : List Value) (op : Op) (R : Candidate) (B : Nat → Candidate)
    (L : Nat → Nat → Candidate) (F : Nat → Candidate) (v : Nat) :
    RealComp op (Leastness op R B L F v) leastnessTerm e := by
  unfold leastnessTerm Leastness
  apply evalLam
  intro st hst
  apply evalLam
  intro step hstep
  apply evalLam
  intro w hw
  apply evalApp (evalVar rfl (hst v))
  apply evalLam
  intro k hk
  apply evalApp (evalVar rfl hw)
  apply evalLam
  intro a ha
  apply evalApp
  · apply evalApp
    · exact evalOpen (evalVar rfl ha) F
    · apply evalNumLam
      intro x
      apply evalLam
      intro bx hbx
      apply evalLam
      intro h hh
      apply evalLam
      intro k' hk'
      apply evalApp (evalVar rfl hk')
      apply evalApp
      · apply evalApp
        · exact evalNumApp (evalVar rfl hstep) (.var rfl)
        · exact evalVar rfl hbx
      · apply evalNumLam
        intro u
        apply evalLam
        intro b' hb'
        apply evalLam
        intro l hl
        apply evalApp (evalVar rfl (hst u))
        apply evalApp
        · apply evalApp
          · exact evalNumApp (evalVar rfl hh) (.var rfl)
          · exact evalVar rfl hb'
        · exact evalVar rfl hl
  · exact evalVar rfl hk

theorem leastnessReal (op : Op) (R : Candidate) (B : Nat → Candidate)
    (L : Nat → Nat → Candidate) (F : Nat → Candidate) (v : Nat) :
    RealComp op (Leastness op R B L F v) leastnessTerm [] :=
  leastnessRealIn [] op R B L F v

#print axioms leastnessReal

end ParameterFreeReaders.RowRealizability



namespace ParameterFreeReaders.RowRealizability
open RowReaders

def Stable (op : Op) (R A : Candidate) : Candidate := Arr op (J op R A) A

theorem stBotReal (op : Op) (R : Candidate) :
    RealComp op (Stable op R R) stBot [] := by
  unfold stBot Stable
  apply evalLam
  intro u hu
  apply evalApp (evalVar rfl hu)
  apply evalLam
  intro r hr
  exact evalVar rfl hr

theorem stJReal (op : Op) (R A : Candidate) :
    RealComp op (Stable op R (J op R A)) stJ [] := by
  unfold stJ Stable
  apply evalLam
  intro u hu
  apply evalLam
  intro k hk
  apply evalApp (evalVar rfl hu)
  apply evalLam
  intro q hq
  exact evalApp (evalVar rfl hq) (evalVar rfl hk)

theorem stArrowReal (op : Op) (R A B : Candidate) :
    RealComp op (Arr op (Stable op R B) (Stable op R (Arr op A B))) stArrow [] := by
  unfold stArrow Stable
  apply evalLam
  intro s hs
  apply evalLam
  intro u hu
  apply evalLam
  intro a ha
  apply evalApp (evalVar rfl hs)
  apply evalLam
  intro k hk
  apply evalApp (evalVar rfl hu)
  apply evalLam
  intro f hf
  exact evalApp (evalVar rfl hk) (evalApp (evalVar rfl hf) (evalVar rfl ha))

theorem stNumReal (op : Op) (R : Candidate) (F : Nat → Candidate) :
    RealComp op (Arr op (StableAll op R F) (Stable op R (NumAll op F))) stArrow [] := by
  unfold stArrow Stable
  apply evalLam
  intro s hs
  apply evalLam
  intro u hu
  apply evalNumLam
  intro a
  apply evalApp (evalVar rfl (hs a))
  apply evalLam
  intro k hk
  apply evalApp (evalVar rfl hu)
  apply evalLam
  intro f hf
  exact evalApp (evalVar rfl hk) (evalNumApp (evalVar rfl hf) (.var rfl))

#print axioms stBotReal
#print axioms stJReal
#print axioms stArrowReal
#print axioms stNumReal

end ParameterFreeReaders.RowRealizability

