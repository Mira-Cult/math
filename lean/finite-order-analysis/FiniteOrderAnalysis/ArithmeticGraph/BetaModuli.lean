import FiniteOrderAnalysis.ArithmeticGraph.Modular

namespace Aperture.Names.Mixed.Numerics
open Z3Source Z3Source.Diagram Bridge Formula
noncomputable section
variable {B : Base}
local instance : Std.Associative (fun a b : Q B=>a+b) := ⟨add_assoc⟩
local instance : Std.Commutative (fun a b : Q B=>a+b) := ⟨add_comm⟩
local instance : Std.Associative (fun a b : Q B=>a*b) := ⟨mul_assoc⟩
local instance : Std.Commutative (fun a b : Q B=>a*b) := ⟨mul_comm⟩

def modulus (d i : Q B) := S (S i*d)

theorem modulus_eq (d i : Q B) : modulus d i=oneQ+S i*d := by rw [modulus,oneQ,s_add,zero_add]

theorem modulus_pos (d i : Q B) : modulus d i≠0 := S_ne_zero _

theorem inverseBetween {d i j h r : Q B} (e : i+h=j) (hd : d=h*r) :
    HasInverse (modulus d j) (modulus d i) := by
  let m := modulus d j
  let p := S j*d
  have hm : S p=m := rfl
  have e₁ : modulus d i+h*d=m := by
    change modulus d i+h*d=modulus d j
    rw [modulus_eq,modulus_eq,←e,←s_add,add_mul,add_assoc]
  have e₂ : d*S j+oneQ=m := by
    change d*S j+oneQ=modulus d j
    rw [modulus_eq,mul_comm d,add_comm]
  have na : ModEq m (modulus d i) (p*(h*d)) := by
    apply ModEq.zeroPlus _ p hm
    rw [e₁]
    exact ModEq.modulus _
  have nb : ModEq m (d*S j) p := by
    have h := ModEq.zeroPlus (p:=p) (by rw [e₂]; exact ModEq.modulus _) hm
    simpa only [mul_oneQ] using h
  have nc : ModEq m ((d*S j)*(d*S j)) oneQ :=
    (nb.mul nb).trans (ModEq.negSquare p)
  let q := S j*S j*r
  have eq : (h*d)*q=(d*S j)*(d*S j) := by
    dsimp [q]
    rw [hd]
    ac_rfl
  have nn : ModEq m ((h*d)*q) oneQ := by rw [eq]; exact nc
  refine ⟨p*q,?_⟩
  have v := na.mulRight (p*q)
  have rearrange : p*(h*d)*(p*q)=p*p*((h*d)*q) := by ac_rfl
  rw [rearrange] at v
  have final := (ModEq.negSquare p).mul nn
  rw [mul_oneQ] at final
  exact v.trans final

theorem Term.fourth {Y : Type} (B : Base) (a : Y→Assign.Map) :
    Term (ext .nat (ext .nat (ext .nat (ext .nat a)))) (fun y=>lit B y.2.2.2.1) :=
  Term.old (Term.third B a)

theorem Term.fifth {Y : Type} (B : Base) (a : Y→Assign.Map) :
    Term (ext .nat (ext .nat (ext .nat (ext .nat (ext .nat a))))) (fun y=>lit B y.2.2.2.2.1) :=
  Term.old (Term.fourth B a)

theorem Term.sixth {Y : Type} (B : Base) (a : Y→Assign.Map) :
    Term (ext .nat (ext .nat (ext .nat (ext .nat (ext .nat (ext .nat a)))))) (fun y=>lit B y.2.2.2.2.2.1) :=
  Term.old (Term.fifth B a)

theorem Term.seventh {Y : Type} (B : Base) (a : Y→Assign.Map) :
    Term (ext .nat (ext .nat (ext .nat (ext .nat (ext .nat (ext .nat (ext .nat a))))))) (fun y=>lit B y.2.2.2.2.2.2.1) :=
  Term.old (Term.sixth B a)

local macro "arith_expr" : tactic => `(tactic| repeat' first
  | assumption | apply Form.neg | apply Form.arr | apply Form.conj | apply Form.disj
  | apply allQ | apply someQ | apply same | apply seenLe | apply seenLt
  | apply Term.next | apply Term.add | apply Term.sub | apply Term.mul
  | apply Term.here | apply Term.prior | apply Term.third | apply Term.fourth | apply Term.fifth | apply Term.sixth | apply Term.seventh | apply Term.fixed
  | apply Rich.next | apply root | apply Term.old)

theorem commonMultiple (k : Q B) :
    ∃ d : Q B, d≠0 ∧ ∀ i, i≠0 → i≤k → Divides i d := by
  refine inductionQ (P:=fun n=>∃ d, d≠0 ∧ ∀ i, i≠0 → i≤n → Divides i d) ?_ ?_ ?_ k
  · unfold Divides
    arith_expr
  · refine ⟨oneQ,S_ne_zero _,?_⟩
    intro i hi hl
    exact (not_lt hl (lt_of_le (zero_le i) (Ne.symm hi))).elim
  · intro n h
    obtain ⟨d,hd,all⟩:=h
    refine ⟨d*S n,mul_pos hd (S_ne_zero _),?_⟩
    intro i hi hl
    by_cases e : i=S n
    · subst i
      exact ⟨d,mul_comm _ _⟩
    · have l := le_of_lt_s (lt_of_le hl e)
      obtain ⟨a,ea⟩:=all i hi l
      exact ⟨a*S n,by rw [ea,mul_assoc]⟩

theorem belowSlot {d i : Q B} (_h : d≠0) : d<modulus d i := by
  have onele : d≤S i*d := by
    rw [s_mul]
    exact plusLeft _ _
  exact lt_s onele

theorem paddedMultiple (k c x : Q B) :
    ∃ d : Q B, d≠0 ∧ S (S k*c)<d ∧ x<d ∧
      ∀ i, i≠0 → i≤k → Divides i d := by
  obtain ⟨v,hv,div⟩ := commonMultiple k
  let w := S (S (S k*c)+x)
  have vw : w≤v*w := by
    obtain ⟨z,hz⟩:=(split v).resolve_left hv
    rw [hz,s_mul]
    exact plusLeft _ _
  refine ⟨v*w,mul_pos hv (S_ne_zero _),?_ ,?_ ,?_⟩
  · exact lt_le_trans (lt_s (plusRight _ _)) vw
  · exact lt_le_trans (lt_s (plusLeft _ _)) vw
  · intro i hi hl
    obtain ⟨a,e⟩ := div i hi hl
    exact ⟨a*w,by rw [e,mul_assoc]⟩

#print axioms inverseBetween
#print axioms commonMultiple
#print axioms paddedMultiple
end
end Aperture.Names.Mixed.Numerics
