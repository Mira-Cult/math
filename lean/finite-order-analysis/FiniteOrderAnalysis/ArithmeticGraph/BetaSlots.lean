import FiniteOrderAnalysis.ArithmeticGraph.BetaModuli

namespace Aperture.Names.Mixed.Numerics
open Z3Source Z3Source.Diagram Bridge Formula
noncomputable section
variable {B : Base}
local instance : Std.Associative (fun a b : Q B=>a+b) := ⟨add_assoc⟩
local instance : Std.Commutative (fun a b : Q B=>a+b) := ⟨add_comm⟩
local instance : Std.Associative (fun a b : Q B=>a*b) := ⟨mul_assoc⟩
local instance : Std.Commutative (fun a b : Q B=>a*b) := ⟨mul_comm⟩

theorem add_lt_left {x y : Q B} (h : x<y) (z : Q B) : z+x<z+y := by
  have e := add_le h z
  rw [add_s] at e
  exact e

theorem remUnique {n m p q r s : Q B} (a : n=p*m+r) (b : n=q*m+s)
    (hr : r<m) (hs : s<m) : r=s := by
  rcases trichotomy p q with h|rfl|h
  · have e := mul_le_right h m
    rw [s_mul] at e
    have l := lt_le_trans (add_lt_left hr (p*m)) (le_trans e (plusRight (q*m) s))
    exact (lt_ne l (a.symm.trans b)).elim
  · exact cancel_add (a.symm.trans b)
  · have e := mul_le_right h m
    rw [s_mul] at e
    have l := lt_le_trans (add_lt_left hs (q*m)) (le_trans e (plusRight (p*m) r))
    exact (lt_ne l (b.symm.trans a)).elim

theorem ModEq.small {m r s : Q B} (h : ModEq m r s) (hr : r<m) (hs : s<m) : r=s := by
  obtain ⟨a,b,e⟩:=h
  apply remUnique (n:=r+m*a) (m:=m) (p:=a) (q:=b)
  · ac_rfl
  · exact e.trans (by ac_rfl)
  · exact hr
  · exact hs

def Beta (b c i u : Q B) : Prop := (∃ q,b=q*(modulus c i)+u) ∧ u<modulus c i

theorem betaExists (b c i : Q B) : ∃ u, Beta b c i u := by
  obtain ⟨q,r,eq,h⟩:= remDiv b (modulus c i) (modulus_pos c i)
  exact ⟨r,⟨q,eq⟩,h⟩

theorem betaUnique {b c i u v : Q B} (h : Beta b c i u) (k : Beta b c i v) : u=v := by
  obtain ⟨⟨q,e⟩,hu⟩:=h
  obtain ⟨⟨r,f⟩,hv⟩:=k
  exact remUnique e f hu hv

theorem Beta.congruence {b c i u : Q B} (h : Beta b c i u) :
    ModEq (modulus c i) b u := by
  obtain ⟨⟨q,e⟩,_⟩:=h
  refine ⟨0,q,?_⟩
  rw [mul_zero,add_zero,e]
  ac_rfl

theorem betaOfCongruence {b c i u : Q B} (h : ModEq (modulus c i) b u)
    (hu : u<modulus c i) : Beta b c i u := by
  obtain ⟨v,hv⟩:=betaExists b c i
  have e := ModEq.small (hv.congruence.symm.trans h) hv.2 hu
  exact e ▸ hv

variable {Y : Type} {a : Y → Assign.Map} {f g h l : Y → Q B}

theorem Term.modulus (u : Term a f) (v : Term a g) :
    Term a (fun y=>modulus (f y) (g y)) := (v.next.mul u).next

theorem Form.modEq (u : Term a f) (v : Term a g) (w : Term a h) :
    Form B.table a (fun y=>ModEq (f y) (g y) (h y)) := by
  apply someQ; apply someQ
  exact same (v.old.old.add (u.old.old.mul (Term.prior B _)))
    (w.old.old.add (u.old.old.mul (Term.here B _)))

theorem Form.divides (u : Term a f) (v : Term a g) :
    Form B.table a (fun y=>Divides (f y) (g y)) := by
  apply someQ
  exact same v.old (u.old.mul (Term.here B _))

theorem Form.hasInverse (u : Term a f) (v : Term a g) (r : Rich a) :
    Form B.table a (fun y=>HasInverse (f y) (g y)) := by
  apply someQ
  exact Form.modEq u.old (v.old.mul (Term.here B _)) (Term.fixed (r.next _) oneQ)

theorem Form.beta (u : Term a f) (v : Term a g) (w : Term a h) (x : Term a l) :
    Form B.table a (fun y=>Beta (f y) (g y) (h y) (l y)) := by
  apply Form.conj
  · apply someQ
    exact same u.old ((Term.here B _).mul ((v.modulus w).old) |>.add x.old)
  · exact seenLt x (v.modulus w)

def Target (b c k x i u : Q B) : Prop :=
  (i<k ∧ Beta b c i u) ∨ (i=k ∧ u=x)

theorem targetExists {b c k x i : Q B} (h : i≤k) :
    ∃ u, Target b c k x i u := by
  by_cases e : i=k
  · exact ⟨x,Or.inr ⟨e,rfl⟩⟩
  · obtain ⟨u,hu⟩:=betaExists b c i
    exact ⟨u,Or.inl ⟨lt_of_le h e,hu⟩⟩

theorem targetUnique {b c k x i u v : Q B} (h : Target b c k x i u)
    (k' : Target b c k x i v) : u=v := by
  rcases h with ⟨hlt,hb⟩|⟨e,hu⟩ <;> rcases k' with ⟨h'lt,h'b⟩|⟨e',hv⟩
  · exact betaUnique hb h'b
  · exact (lt_ne hlt e').elim
  · exact (lt_ne h'lt e).elim
  · exact hu.trans hv.symm

theorem targetSmall {b c k x i u d : Q B} (hd : d≠0) (hc : modulus c k<d) (hx : x<d)
    (h : Target b c k x i u) : u<modulus d i := by
  rcases h with ⟨hi,hb⟩|⟨_,rfl⟩
  · have e := mul_le_right (s_mono (lt_le hi)) c
    have e' : modulus c i≤modulus c k := s_mono e
    exact lt_trans (lt_le_trans hb.2 e') (lt_trans hc (belowSlot hd))
  · exact lt_trans hx (belowSlot hd)

#print axioms betaExists
#print axioms betaUnique
#print axioms betaOfCongruence
#print axioms Form.beta
end
end Aperture.Names.Mixed.Numerics
