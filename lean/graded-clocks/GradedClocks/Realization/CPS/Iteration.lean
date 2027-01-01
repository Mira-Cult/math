import GradedClocks.Realization.CPS.Elaboration
namespace Aperture.Pure.LazyCPS
set_option autoImplicit false
local infixl:70 " @s " => S.app
local notation "v[" i "]" => S.var i
local notation "λs " t => S.lam t

def loopBody : S := v[2] @s (succTerm @s v[1]) @s (v[3] @s v[1] @s v[0])
def loopStep : S := λs λs λs loopBody
def loopBase : S := λs λs v[0]
def loopTerm : S :=
  .spec v[2] @s loopStep @s loopBase @s numeral 0 @s v[1]
def loopElab (n z s : S) : S := (λs λs λs loopTerm) @s n @s z @s s

def BIndexed (g : Nat→Nat) (f : BValue) (i n : Nat)
    (z : BValue) (q : Nat) (P : BValue→Prop) (w : Nat) : Prop :=
  match n with
  | 0 => P z ∧ q=w
  | n+1 => ∀ k, BNum g i k → ∃ h b r s, BApply g f k q h r ∧ BApply g h z r b s ∧
        BIndexed g f (i+1) n b s P w

def KRep (g : Nat→Nat) (f : BValue) (n : Nat) (k : BValue) : Prop :=
  ∀ i x, BNum g i x → ∃ h, (∀ q, BApply g k x q h q) ∧
    ∀ a q P r, BIndexed g f i n a q P r → ∃ y, BApply g h a q y r ∧ P y

theorem baseRep (g : Nat→Nat) (f : BValue) (ρ : Nat→BValue) :
    KRep g f 0 (.clos (λs v[0]) ρ) := by
  intro i x _
  refine ⟨_,fun _ => .beta (.lam _ _ _),?_⟩
  intro a q P r h
  obtain ⟨hp,rfl⟩ := h
  exact ⟨a,.beta (.var _ _ _),hp⟩

theorem nextRep {g : Nat→Nat} {ρ : Nat→BValue} {n : Nat} {k : BValue}
    (h : KRep g (ρ 0) n k) :
    KRep g (ρ 0) (n+1) (.clos (λs loopBody) (bExtend k ρ)) := by
  intro i x hx
  refine ⟨_,fun _ => .beta (.lam _ _ _),?_⟩
  intro a q P r hi
  have first := hi
  unfold BIndexed at first
  obtain ⟨w,hw,hrep⟩ := succRep hx (bExtend a (bExtend x (bExtend k ρ))) q
  obtain ⟨b,z,r1,r2,hb,hba,tail⟩ := first x hx
  obtain ⟨c,hc,hcy⟩ := h _ w hrep
  obtain ⟨y,hy,hP⟩ := hcy _ _ _ _ tail
  exact ⟨y,.beta (.app (.app (.var _ _ _) (.app (.lam _ _ _) (.var _ _ _) hw) (hc q))
        (.app (.app (.var _ _ _) (.var _ _ _) hb) (.var _ _ _) hba) hy),hP⟩



theorem buildLoop (g : Nat→Nat) (ρ : Nat→BValue) (n q : Nat) :
    ∃ k, BIterate g (.clos (λs λs loopBody) ρ) n (.clos (λs v[0]) ρ) q k q ∧
      KRep g (ρ 0) n k := by
  induction n with
  | zero => exact ⟨_,.zero _ _ _,baseRep _ _ _⟩
  | succ n ih =>
    obtain ⟨k,hk,hr⟩ := ih
    have add : ∀ {n x y z : BValue} {m q r s : Nat},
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
    exact ⟨_,add hk (.beta (.lam _ _ _)),nextRep hr⟩

theorem loopTermEval {g : Nat→Nat} {ρ : Nat→BValue} {n q r : Nat} {P : BValue→Prop}
    (hn : BNum g n (ρ 2)) (hi : BIndexed g (ρ 0) 0 n (ρ 1) q P r) :
    ∃ v, BEval g loopTerm ρ q v r ∧ P v := by
  obtain ⟨k,hk,hr⟩ := buildLoop g ρ n q
  obtain ⟨b,hb⟩ := hn
  obtain ⟨ho,hf⟩ := hb q
  obtain ⟨c,hc,hx⟩ := hf (.clos (λs λs loopBody) ρ)
  obtain ⟨d,hd,he⟩ := hr 0 _ (numeralRep g 0 ρ)
  obtain ⟨v,hv,hP⟩:=he _ _ _ _ hi
  exact ⟨v,.app (.app (.app (.app (.spec (.var _ _ _) ho) (.lam _ _ _) hc)
    (.lam _ _ _) (hx _ _ _ _ hk)) (.gen _ _ _) (hd q)) (.var _ _ _) hv,hP⟩

#print axioms loopTermEval
end Aperture.Pure.LazyCPS
