import GradedClocks.Realization.CPS.Pairs
import ArithmeticCoding.Pairing
namespace Aperture.Pure.LazyCPS
set_option autoImplicit false
local infixl:70 " @s " => S.app
local notation "v[" i "]" => S.var i
local notation "λs " t => S.lam t

/-- In environment b,a,p,..., the two branches are
pair(succ b,0), and (under the ignored iterator variable)
pair(pred a,succ b). The Church conditional evaluates the base eagerly. -/
def decodeChoice : S :=
  .spec v[1] @s (λs (pairTerm @s (predTerm @s v[2]) @s (succTerm @s v[1]))) @s
    (pairTerm @s (succTerm @s v[0]) @s numeral 0)
def decodeStepBody : S :=
  (λs ((λs decodeChoice) @s (secondTerm @s v[1]))) @s (firstTerm @s v[0])
def decodeStep : S := λs decodeStepBody
def decodeTerm : S := λs (firstTerm @s (.spec v[0] @s decodeStep @s zeroPair))

theorem decodeChoiceEval {g : Nat→Nat} {ρ : Nat→BValue} {q a b : Nat}
    (ha : BNum g a (ρ 1)) (hb : BNum g b (ρ 0)) :
    ∃ v, BEval g decodeChoice ρ q v q ∧
      BPair g (if a=0 then b+1 else a-1) (if a=0 then 0 else b+1) v := by
  obtain ⟨x,hx,hr⟩:=succEval (.var 0 ρ q) hb
  have hz : BEval g (pairTerm @s (succTerm @s v[0]) @s numeral 0) ρ q
      (pairValue ρ x (.poly (λs λs numeralBody 0) ρ)) q := pairEval hx (.gen _ _ _)
  let f := BValue.clos (pairTerm @s (predTerm @s v[2]) @s (succTerm @s v[1])) ρ
  let p := pairValue ρ x (.poly (λs λs numeralBody 0) ρ)
  have hbase : BPair g (b+1) 0 p := ⟨ρ,x,_,hr,numeralRep _ _ _,rfl⟩
  have hnum := ha
  obtain ⟨o,ho⟩:=ha
  obtain ⟨hop,hf⟩:=ho q
  obtain ⟨c,hc,hiter⟩:=hf f
  have positive : ∀ k, ∀ u, ∃ v, BIterate g f (k+1) u q v q ∧ BPair g (a-1) (b+1) v := by
    intro k
    induction k with
    | zero =>
      intro u
      obtain ⟨l,hl,hlr⟩:=predEval (.var 2 (bExtend u ρ) q) hnum
      obtain ⟨r,hr,hrt⟩:=succEval (.var 1 (bExtend u ρ) q) hb
      exact ⟨_,.succ (.beta (pairEval hl hr)) (.zero _ _ _),⟨_,l,r,hlr,hrt,rfl⟩⟩
    | succ k ih =>
      intro u
      obtain ⟨l,hl,_⟩:=predEval (.var 2 (bExtend u ρ) q) hnum
      obtain ⟨r,hr,_⟩:=succEval (.var 1 (bExtend u ρ) q) hb
      obtain ⟨v,hv,hvr⟩:=ih (pairValue (bExtend u ρ) l r)
      exact ⟨v,.succ (.beta (pairEval hl hr)) hv,hvr⟩
  cases a with
  | zero =>
    exact ⟨p,.app (.app (.spec (.var _ _ _) hop) (.lam _ _ _) hc) hz
      (hiter _ _ _ _ (.zero _ _ _)),by simpa using hbase⟩
  | succ a =>
    obtain ⟨v,hv,hvr⟩:=positive a p
    exact ⟨v,.app (.app (.spec (.var _ _ _) hop) (.lam _ _ _) hc) hz
      (hiter _ _ _ _ hv),by simpa using hvr⟩

theorem decodeStepApply {g : Nat→Nat} {ρ : Nat→BValue} {q a b : Nat} {p : BValue}
    (hp : BPair g a b p) :
    ∃ v, BApply g (.clos decodeStepBody ρ) p q v q ∧
      BPair g (if a=0 then b+1 else a-1) (if a=0 then 0 else b+1) v := by
  obtain ⟨x,hx,hr⟩:=firstEval (.var 0 (bExtend p ρ) q) hp
  obtain ⟨y,hy,hs⟩:=secondEval (.var 1 (bExtend x (bExtend p ρ)) q) hp
  obtain ⟨v,hv,hvr⟩:=decodeChoiceEval (ρ:=bExtend y (bExtend x (bExtend p ρ))) (q:=q) hr hs
  exact ⟨v,.beta (.app (.lam _ _ _) hx (.beta (.app (.lam _ _ _) hy (.beta hv)))),hvr⟩

theorem decodeLoop (g : Nat→Nat) (ρ : Nat→BValue) (q n : Nat) {p : BValue}
    (hp : BPair g 0 0 p) :
    ∃ v, BIterate g (.clos decodeStepBody ρ) n p q v q ∧
      BPair g (Aperture.Batch.decode n).1 (Aperture.Batch.decode n).2 v := by
  induction n with
  | zero => exact ⟨p,.zero _ _ _,hp⟩
  | succ n ih =>
    obtain ⟨v,hv,hr⟩:=ih
    obtain ⟨w,hw,hwr⟩:=decodeStepApply (ρ:=ρ) (q:=q) hr
    have append : ∀ {n x y z : BValue} {m q r s : Nat},
        BIterate g n m x q y r → BApply g n y r z s → BIterate g n (m+1) x q z s := by
      intro f x y z m
      induction m generalizing x y z with
      | zero =>
        intro q r s h e
        cases h
        exact .succ e (.zero _ _ _)
      | succ m ih =>
        intro q r s h e
        cases h with
        | succ h1 h2 => exact .succ h1 (ih h2 e)
    refine ⟨w,append hv hw,?_⟩
    rw [Aperture.Batch.decode]
    cases e : Aperture.Batch.decode n with
    | mk a b => rw [e] at hwr; cases a <;> simpa using hwr

theorem decodeEval {g : Nat→Nat} {ρ : Nat→BValue} {t : S} {q n : Nat} {v : BValue}
    (ht : BEval g t ρ q v q) (hv : BNum g n v) :
    ∃ w, BEval g (decodeTerm @s t) ρ q w q ∧ BNum g (Aperture.Batch.decode n).1 w := by
  let e := bExtend v ρ
  obtain ⟨p,hp,hr⟩ := zeroPairEval g e q
  obtain ⟨w,hw,hwr⟩ := decodeLoop g e q n hr
  obtain ⟨b,hb⟩ := hv
  obtain ⟨ho,hf⟩ := hb q
  obtain ⟨c,hc,hx⟩ := hf (.clos decodeStepBody e)
  have he : BEval g (.spec v[0] @s decodeStep @s zeroPair) e q w q :=
    .app (.app (.spec (.var _ _ _) ho) (.lam _ _ _) hc) hp (hx _ _ _ _ hw)
  obtain ⟨u,hu,hur⟩ := firstEval he hwr
  exact ⟨u,.app (.lam _ _ _) ht (.beta hu),hur⟩
#print axioms decodeEval
end Aperture.Pure.LazyCPS
