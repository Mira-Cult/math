import FiniteOrderAnalysis.ArithmeticGraph.OrderedSemiring

/-! Signed congruences on the actual Henkin arithmetic quotient.
No quotient field, gcd operation or externally finite sequence is used. -/
namespace Aperture.Names.Mixed.Numerics
open Z3Source Z3Source.Diagram Bridge Formula
noncomputable section
variable {B : Base}
local instance : Std.Associative (fun a b : Q B=>a+b) := ⟨add_assoc⟩
local instance : Std.Commutative (fun a b : Q B=>a+b) := ⟨add_comm⟩
local instance : Std.Associative (fun a b : Q B=>a*b) := ⟨mul_assoc⟩
local instance : Std.Commutative (fun a b : Q B=>a*b) := ⟨mul_comm⟩

def ModEq (m x y : Q B) : Prop := ∃ a b, x+m*a=y+m*b

theorem ModEq.refl (m x : Q B) : ModEq m x x := ⟨0,0,rfl⟩

theorem ModEq.symm {m x y : Q B} (h : ModEq m x y) : ModEq m y x := by
  obtain ⟨a,b,e⟩:=h
  exact ⟨b,a,e.symm⟩

theorem ModEq.trans {m x y z : Q B} (h : ModEq m x y) (k : ModEq m y z) :
    ModEq m x z := by
  obtain ⟨a,b,e⟩:=h
  obtain ⟨c,d,f⟩:=k
  refine ⟨a+c,b+d,?_⟩
  simp only [mul_add]
  calc
    x+(m*a+m*c) = (x+m*a)+m*c := by ac_rfl
    _ = (y+m*b)+m*c := by rw [e]
    _ = (y+m*c)+m*b := by ac_rfl
    _ = (z+m*d)+m*b := by rw [f]
    _ = z+(m*b+m*d) := by ac_rfl

theorem ModEq.add {m a b c d : Q B} (h : ModEq m a b) (k : ModEq m c d) :
    ModEq m (a+c) (b+d) := by
  obtain ⟨u,v,e⟩:=h
  obtain ⟨w,x,f⟩:=k
  refine ⟨u+w,v+x,?_⟩
  simp only [mul_add]
  calc
    a+c+(m*u+m*w) = (a+m*u)+(c+m*w) := by ac_rfl
    _ = (b+m*v)+(d+m*x) := by rw [e,f]
    _ = b+d+(m*v+m*x) := by ac_rfl

theorem ModEq.mulRight {m a b : Q B} (h : ModEq m a b) (x : Q B) :
    ModEq m (a*x) (b*x) := by
  obtain ⟨u,v,e⟩:=h
  refine ⟨u*x,v*x,?_⟩
  simpa only [mul_assoc,add_mul] using congrArg (fun a=>a*x) e

theorem ModEq.mulLeft {m a b : Q B} (h : ModEq m a b) (x : Q B) :
    ModEq m (x*a) (x*b) := by
  simpa only [mul_comm x] using h.mulRight x

theorem ModEq.mul {m a b c d : Q B} (h : ModEq m a b) (k : ModEq m c d) :
    ModEq m (a*c) (b*d) := (h.mulRight c).trans (k.mulLeft b)

theorem ModEq.addCancel {m a b c : Q B} (h : ModEq m (a+c) (b+c)) :
    ModEq m a b := by
  obtain ⟨u,v,e⟩:=h
  refine ⟨u,v,?_⟩
  apply add_cancel (z:=c)
  calc
    (a+m*u)+c = (a+c)+m*u := by ac_rfl
    _ = (b+c)+m*v := e
    _ = (b+m*v)+c := by ac_rfl

theorem ModEq.multiple (m x : Q B) : ModEq m (m*x) 0 :=
  ⟨0,x,by rw [mul_zero,add_zero,zero_add]⟩

theorem ModEq.modulus (m : Q B) : ModEq m m 0 := by
  simpa only [mul_oneQ] using ModEq.multiple m oneQ

theorem ModEq.zeroPlus {m x y : Q B} (h : ModEq m (x+y) 0) (p : Q B)
    (hm : S p=m) : ModEq m x (p*y) := by
  apply ModEq.addCancel (c:=y)
  have e : p*y+y=m*y := by rw [←s_mul,hm]
  rw [e]
  exact h.trans (ModEq.multiple m y).symm

theorem ModEq.negSquare (p : Q B) : ModEq (S p) (p*p) oneQ := by
  apply ModEq.addCancel (c:=p)
  have h : p*p+p=S p*p := (s_mul p p).symm
  have h' : oneQ+p=S p := by rw [oneQ,s_add,zero_add]
  rw [h,h']
  exact (ModEq.multiple (S p) p).trans (ModEq.modulus (S p)).symm

def Divides (a b : Q B) : Prop := ∃ x, b=a*x
def HasInverse (m a : Q B) : Prop := ∃ b, ModEq m (a*b) oneQ

theorem HasInverse.one (m : Q B) : HasInverse m oneQ :=
  ⟨oneQ,by rw [mul_oneQ]; exact ModEq.refl _ _⟩

theorem HasInverse.mul {m a b : Q B} (h : HasInverse m a) (k : HasInverse m b) :
    HasInverse m (a*b) := by
  obtain ⟨u,e⟩:=h
  obtain ⟨v,f⟩:=k
  refine ⟨u*v,?_⟩
  have t := e.mul f
  rw [mul_oneQ] at t
  have ee : a*b*(u*v)=a*u*(b*v) := by ac_rfl
  rw [ee]; exact t

theorem adjusted {m M z u p a : Q B} (hm : S p=m) (ha : ModEq m (M*a) oneQ) :
    ModEq m (z+M*a*(u+p*z)) u := by
  have h := (ModEq.refl m z).add (ha.mulRight (u+p*z))
  rw [oneQ_mul] at h
  have e : z+(u+p*z)=u+m*z := by
    rw [←hm,s_mul]; ac_rfl
  rw [e] at h
  exact h.trans (by
    have t := (ModEq.refl m u).add (ModEq.multiple m z)
    rw [add_zero] at t
    exact t)

#print axioms ModEq.trans
#print axioms ModEq.negSquare
#print axioms adjusted
end
end Aperture.Names.Mixed.Numerics
