import FiniteOrderAnalysis.ArithmeticGraph.SyntaxArithmetic

namespace Aperture.Names.Mixed.Numerics
open Z3Source Z3Source.Diagram Bridge Formula
noncomputable section
variable {B : Base}
local macro "arith_expr" : tactic => `(tactic| repeat' first
  | assumption | apply Form.arr | apply Form.conj | apply Form.disj | apply Form.neg
  | apply allQ | apply someQ | apply same | apply seenLe | apply seenLt
  | apply Term.next | apply Term.add | apply Term.sub | apply Term.mul
  | apply Term.here | apply Term.prior | apply Term.third | apply Term.fixed
  | apply Rich.next | apply root | apply Term.old)

def oneQ : Q B := S 0

@[simp] theorem zero_mul (x : Q B) : 0*x=0 := by
  refine inductionQ (P:=fun n=>0*n=0) ?_ (mul_zero _) ?_ x
  · arith_expr
  · intro n h; rw [mul_s,h,add_zero]

@[simp] theorem mul_oneQ (x : Q B) : x*oneQ=x := by rw [oneQ,mul_s,mul_zero,zero_add]

theorem s_mul (x y : Q B) : S x*y=x*y+y := by
  refine inductionQ (P:=fun i=>S x*i=x*i+i) ?_ ?_ ?_ y
  · arith_expr
  · simp
  · intro i h
    rw [mul_s,mul_s,h,add_s,add_s,add_assoc,add_assoc,add_comm i x]

theorem mul_comm (x y : Q B) : x*y=y*x := by
  refine inductionQ (P:=fun i=>x*i=i*x) ?_ ?_ ?_ y
  · arith_expr
  · simp
  · intro i h; rw [mul_s,s_mul,h]

theorem mul_add (x y z : Q B) : x*(y+z)=x*y+x*z := by
  refine inductionQ (P:=fun i=>x*(y+i)=x*y+x*i) ?_ ?_ ?_ z
  · arith_expr
  · simp
  · intro i h
    rw [add_s,mul_s,mul_s,h,add_assoc]

theorem add_mul (x y z : Q B) : (x+y)*z=x*z+y*z := by
  rw [mul_comm (x+y) z,mul_add,mul_comm z x,mul_comm z y]

theorem mul_assoc (x y z : Q B) : x*y*z=x*(y*z) := by
  refine inductionQ (P:=fun i=>x*y*i=x*(y*i)) ?_ ?_ ?_ z
  · arith_expr
  · simp
  · intro i h; rw [mul_s,mul_s,mul_add,h]

@[simp] theorem oneQ_mul (x : Q B) : oneQ*x=x := by rw [mul_comm,mul_oneQ]

theorem mul_le_right {x y : Q B} (h : x≤y) (z : Q B) : x*z≤y*z := by
  obtain ⟨v,rfl⟩:=h
  exact ⟨v*z,(add_mul _ _ _).symm⟩

theorem mul_le_left {x y : Q B} (h : x≤y) (z : Q B) : z*x≤z*y := by
  simpa only [mul_comm z] using mul_le_right h z

theorem mul_lt_right {x y z : Q B} (h : x<y) (hz : z≠0) : x*z<y*z := by
  obtain ⟨a,e⟩:=h
  obtain ⟨v,rfl⟩:=(split z).resolve_left hz
  refine ⟨a*S v+v,?_⟩
  rw [←e,add_mul,s_mul]
  simp only [s_add,add_s,add_assoc]
  rw [add_comm (a*S v) v]

theorem mul_lt_left {x y z : Q B} (h : x<y) (hz : z≠0) : z*x<z*y := by
  simpa only [mul_comm z] using mul_lt_right h hz

theorem mul_pos {x y : Q B} (hx : x≠0) (hy : y≠0) : x*y≠0 := by
  have h : 0<x := lt_of_le (zero_le x) (Ne.symm hx)
  have e := mul_lt_right h hy
  rw [zero_mul] at e
  exact (lt_ne e).symm

theorem remDiv (n m : Q B) (hm : m≠0) :
    ∃ q r, n=q*m+r ∧ r<m := by
  refine inductionQ (P:=fun i=>∃q r,i=q*m+r ∧ r<m) ?_ ?_ ?_ n
  · arith_expr
  · exact ⟨0,0,by rw [zero_mul,add_zero],lt_of_le (zero_le m) (Ne.symm hm)⟩
  · intro i hi
    obtain ⟨q,r,e,h⟩:=hi
    by_cases h' : S r=m
    · refine ⟨S q,0,?_ ,lt_of_le (zero_le m) (Ne.symm hm)⟩
      rw [add_zero,s_mul,e,←add_s,h']
    · refine ⟨q,S r,?_ ,lt_of_le h h'⟩
      rw [e,add_s]

#print axioms mul_assoc
#print axioms remDiv
end
end Aperture.Names.Mixed.Numerics
