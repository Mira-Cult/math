import FiniteOrderAnalysis.ArithmeticGraph.BetaSlots

namespace Aperture.Names.Mixed.Numerics
open Z3Source Z3Source.Diagram Bridge Formula
noncomputable section
variable {B : Base}
local instance : Std.Associative (fun a b : Q B=>a+b) := ⟨add_assoc⟩
local instance : Std.Commutative (fun a b : Q B=>a+b) := ⟨add_comm⟩
local instance : Std.Associative (fun a b : Q B=>a*b) := ⟨mul_assoc⟩
local instance : Std.Commutative (fun a b : Q B=>a*b) := ⟨mul_comm⟩

theorem Form.target {Y : Type} {a : Y→Assign.Map}
    {b c k x i u : Y→Q B}
    (hb : Term a b) (hc : Term a c) (hk : Term a k) (hx : Term a x)
    (hi : Term a i) (hu : Term a u) :
    Form B.table a (fun y=>Target (b y) (c y) (k y) (x y) (i y) (u y)) :=
  Form.disj (Form.conj (seenLt hi hk) (Form.beta hb hc hi hu))
    (Form.conj (same hi hk) (same hu hx))

def CRT (d b c k x i z M : Q B) : Prop :=
  M≠0 ∧
  (∀ j, j<i → Divides (modulus d j) M ∧
    ∀ u, Target b c k x j u → ModEq (modulus d j) z u) ∧
  (∀ j, i≤j → j≤k → HasInverse (modulus d j) M)

local macro "arith_expr" : tactic => `(tactic| repeat' first
  | assumption | apply Form.neg | apply Form.arr | apply Form.conj | apply Form.disj
  | apply allQ | apply someQ | apply same | apply seenLe | apply seenLt
  | apply Form.target | apply Form.modEq | apply Form.divides | apply Form.hasInverse
  | apply Term.modulus | apply Term.next | apply Term.add | apply Term.sub | apply Term.mul
  | apply Term.here | apply Term.prior | apply Term.third | apply Term.fourth | apply Term.fifth | apply Term.sixth | apply Term.seventh | apply Term.fixed
  | apply Rich.next | apply root | apply Term.old)

theorem crtExists (b c k x d : Q B)
    (div : ∀ i, i≠0 → i≤k → Divides i d) :
    ∃ z M, CRT d b c k x (S k) z M := by
  have all := inductionQ (B:=B) (P:=fun i=>i≤S k→∃ z M, CRT d b c k x i z M)
    (by unfold CRT; arith_expr)
    (by
      intro _
      refine ⟨0,oneQ,S_ne_zero _,?_ ,?_⟩
      · intro j h; exact (no_lt_zero j h).elim
      · intro j _ _; exact HasInverse.one _)
    (by
      intro i hi hi'
      have hik : i≤k := s_cancel hi'
      obtain ⟨z,M,hM,done,todo⟩:=hi (le_trans (le_s _) hi')
      obtain ⟨u,hu⟩:=targetExists (b:=b) (c:=c) (x:=x) hik
      let m := modulus d i
      let p := S i*d
      obtain ⟨a,ha⟩:=todo i (le_refl _) hik
      let z' := z+M*a*(u+p*z)
      refine ⟨z',M*m,mul_pos hM (modulus_pos _ _),?_ ,?_⟩
      · intro j hj
        have hj' := le_of_lt_s hj
        by_cases ej : j=i
        · subst j
          refine ⟨⟨M,mul_comm _ _⟩,?_⟩
          intro v hv
          have eq := targetUnique hu hv
          rw [←eq]
          exact adjusted (m:=m) (M:=M) (z:=z) (u:=u) (p:=p) (a:=a) rfl ha
        · have hji := lt_of_le hj' ej
          obtain ⟨⟨q,eq⟩,pair⟩:=done j hji
          refine ⟨⟨q*m,by rw [eq,mul_assoc]⟩,?_⟩
          intro v hv
          have t : ModEq (modulus d j) z' z := by
            unfold z'
            have e : M*a*(u+p*z)=modulus d j*(q*a*(u+p*z)) := by
              rw [eq]; ac_rfl
            rw [e]
            have t := (ModEq.refl (modulus d j) z).add
              (ModEq.multiple (modulus d j) (q*a*(u+p*z)))
            simpa only [add_zero] using t
          exact t.trans (pair _ hv)
      · intro j hj hjk
        have previous := todo j (le_trans (le_s _) hj) hjk
        obtain ⟨v,e⟩:=hj
        let h := S v
        have eh : i+h=j := by change i+S v=j; rw [add_s,←s_add,e]
        have hl : h≤k := le_trans (eh ▸ plusLeft i h) hjk
        obtain ⟨r,hr⟩:=div h (S_ne_zero v) hl
        exact previous.mul (inverseBetween eh hr))
    (S k)
  exact all (le_refl _)

theorem betaExtend (b c k x : Q B) :
    ∃ b' c', (∀ i u, i<k → Beta b c i u → Beta b' c' i u) ∧ Beta b' c' k x := by
  obtain ⟨d,hd,hdc,hdx,hdiv⟩:=paddedMultiple k c x
  obtain ⟨z,M,_,all,_⟩ := crtExists b c k x d hdiv
  refine ⟨z,d,?_ ,?_⟩
  · intro i u hi hu
    have h := all i (lt_le_trans hi (le_s _))
    have t : Target b c k x i u := Or.inl ⟨hi,hu⟩
    exact betaOfCongruence (h.2 u t) (targetSmall hd hdc hdx t)
  · have h := all k (le_refl _)
    have t : Target b c k x k x := Or.inr ⟨rfl,rfl⟩
    exact betaOfCongruence (h.2 x t) (targetSmall hd hdc hdx t)

#print axioms crtExists
#print axioms betaExtend
end
end Aperture.Names.Mixed.Numerics
