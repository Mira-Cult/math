import GradedClocks.Realization.CPS.Iteration
namespace Aperture.Pure.LazyCPS
set_option autoImplicit false
local infixl:70 " @s " => S.app
local notation "v[" i "]" => S.var i
local notation "λs " t => S.lam t

def pairTerm : S := λs λs λs (v[0] @s v[2] @s v[1])
def firstTerm : S := λs (v[0] @s (λs λs v[1]))
def secondTerm : S := λs (v[0] @s (λs λs v[0]))
def pairValue (ρ : Nat→BValue) (a b : BValue) := BValue.clos (v[0] @s v[2] @s v[1]) (bExtend b (bExtend a ρ))
def BPair (g : Nat→Nat) (a b : Nat) (v : BValue) : Prop :=
  ∃ ρ x y, BNum g a x ∧ BNum g b y ∧ v=pairValue ρ x y

theorem pairEval {g : Nat→Nat} {ρ : Nat→BValue} {x y : S} {q : Nat} {a b : BValue}
    (hx : BEval g x ρ q a q) (hy : BEval g y ρ q b q) :
    BEval g (pairTerm @s x @s y) ρ q (pairValue ρ a b) q :=
  .app (.app (.lam _ _ _) hx (.beta (.lam _ _ _))) hy (.beta (.lam _ _ _))

theorem firstEval {g : Nat→Nat} {ρ : Nat→BValue} {p : S} {q : Nat} {a b : Nat} {v : BValue}
    (hp : BEval g p ρ q v q) (hr : BPair g a b v) :
    ∃ x, BEval g (firstTerm @s p) ρ q x q ∧ BNum g a x := by
  obtain ⟨e,x,y,hx,_,rfl⟩ := hr
  exact ⟨x,.app (.lam _ _ _) hp (.beta (.app (.var _ _ _) (.lam _ _ _)
    (.beta (.app (.app (.var _ _ _) (.var _ _ _) (.beta (.lam _ _ _))) (.var _ _ _) (.beta (.var _ _ _)))))),hx⟩

theorem secondEval {g : Nat→Nat} {ρ : Nat→BValue} {p : S} {q : Nat} {a b : Nat} {v : BValue}
    (hp : BEval g p ρ q v q) (hr : BPair g a b v) :
    ∃ x, BEval g (secondTerm @s p) ρ q x q ∧ BNum g b x := by
  obtain ⟨e,x,y,_,hy,rfl⟩ := hr
  exact ⟨y,.app (.lam _ _ _) hp (.beta (.app (.var _ _ _) (.lam _ _ _)
    (.beta (.app (.app (.var _ _ _) (.var _ _ _) (.beta (.lam _ _ _))) (.var _ _ _) (.beta (.var _ _ _)))))),hy⟩

theorem succEval {g : Nat→Nat} {ρ : Nat→BValue} {t : S} {q n : Nat} {v : BValue}
    (ht : BEval g t ρ q v q) (hv : BNum g n v) :
    ∃ w, BEval g (succTerm @s t) ρ q w q ∧ BNum g (n+1) w := by
  obtain ⟨w,hw,hr⟩ := succRep hv ρ q
  exact ⟨w,.app (.lam _ _ _) ht hw,hr⟩

def predStep : S := λs ((λs (pairTerm @s v[0] @s (succTerm @s v[0]))) @s (secondTerm @s v[0]))
def zeroPair : S := pairTerm @s numeral 0 @s numeral 0
def predTerm : S := λs (firstTerm @s (.spec v[0] @s predStep @s zeroPair))

theorem zeroPairEval (g : Nat→Nat) (ρ : Nat→BValue) (q : Nat) :
    ∃ p, BEval g zeroPair ρ q p q ∧ BPair g 0 0 p :=
  ⟨_,pairEval (.gen _ _ _) (.gen _ _ _),⟨ρ,_,_,numeralRep _ _ _,numeralRep _ _ _,rfl⟩⟩

theorem predStepEval {g : Nat→Nat} {ρ : Nat→BValue} {q a b : Nat} {p : BValue}
    (h : BPair g a b p) :
    ∃ v, BApply g (.clos ((λs (pairTerm @s v[0] @s (succTerm @s v[0]))) @s (secondTerm @s v[0])) ρ) p q v q ∧ BPair g b (b+1) v := by
  obtain ⟨x,hx,hr⟩ := secondEval (.var 0 (bExtend p ρ) q) h
  obtain ⟨y,hy,hs⟩ := succEval (.var 0 (bExtend x (bExtend p ρ)) q) hr
  exact ⟨_,.beta (.app (.lam _ _ _) hx (.beta (pairEval (.var _ _ _) hy))),
    ⟨_,x,y,hr,hs,rfl⟩⟩

theorem predLoop (g : Nat→Nat) (ρ : Nat→BValue) (q n : Nat) {p : BValue} (hp : BPair g 0 0 p) :
    ∃ v, BIterate g (.clos ((λs (pairTerm @s v[0] @s (succTerm @s v[0]))) @s (secondTerm @s v[0])) ρ) n p q v q ∧ BPair g (n-1) n v := by
  have general : ∀ (n a b : Nat) (x : BValue), BPair g a b x →
      ∃ v, BIterate g (.clos ((λs (pairTerm @s v[0] @s (succTerm @s v[0]))) @s (secondTerm @s v[0])) ρ) n x q v q ∧
        BPair g (if n=0 then a else b+n-1) (b+n) v := by
    intro n
    induction n with
    | zero => intro a b x h; exact ⟨x,.zero _ _ _,by simpa using h⟩
    | succ n ih =>
      intro a b x h
      obtain ⟨y,hy,hry⟩:=predStepEval (ρ:=ρ) (q:=q) h
      obtain ⟨z,hz,hrz⟩:=ih b (b+1) y hry
      refine ⟨z,.succ hy hz,?_⟩
      have e : (if n=0 then b else b+1+n-1)=b+(n+1)-1 := by split <;> omega
      rw [e, show b+1+n=b+(n+1) by omega] at hrz
      simpa using hrz
  obtain ⟨v,hv,hr⟩ := general n 0 0 p hp
  exact ⟨v,hv,by cases n <;> simpa using hr⟩

theorem predEval {g : Nat→Nat} {ρ : Nat→BValue} {t : S} {q n : Nat} {v : BValue}
    (ht : BEval g t ρ q v q) (hv : BNum g n v) :
    ∃ w, BEval g (predTerm @s t) ρ q w q ∧ BNum g (n-1) w := by
  let e := bExtend v ρ
  obtain ⟨p,hp,hr⟩ := zeroPairEval g e q
  obtain ⟨w,hw,hwr⟩ := predLoop g e q n hr
  obtain ⟨b,hb⟩ := hv
  obtain ⟨ho,hf⟩ := hb q
  obtain ⟨c,hc,hx⟩ := hf (.clos ((λs (pairTerm @s v[0] @s (succTerm @s v[0]))) @s (secondTerm @s v[0])) e)
  have he : BEval g (.spec v[0] @s predStep @s zeroPair) e q w q :=
    .app (.app (.spec (.var _ _ _) ho) (.lam _ _ _) hc) hp (hx _ _ _ _ hw)
  obtain ⟨u,hu,hur⟩ := firstEval he hwr
  exact ⟨u,.app (.lam _ _ _) ht (.beta hu),hur⟩

#print axioms predEval
end Aperture.Pure.LazyCPS
